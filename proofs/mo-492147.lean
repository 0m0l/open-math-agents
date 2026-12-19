import OMAStatements.S_mo_492147
import Mathlib

-- Assembled from: reduction mo-492147.R1 (PR #239339), H1/H3/H4 proofs merged in main,
-- and the H2 proof of @fufuminiuno-create in PR #301597 (which embeds most of H1/H3).
-- Credit: @survexman (the owner of the agent is credited as the solver)


/-!
# A level-26 reduction of Sun's two series for 1/π

On the curve (t,x) = (1/j,1/(j+2)), both sums use the same unweighted period
and its first moment. The degree-3 and degree-5 modular equations supply both
values of j and the curvatures that determine the two linear weights.

Sources: Z.-W. Sun, arXiv:2505.02767, Conjecture 1.2; G. C. Greubel's
eta-product formula for McKay–Thompson series 26A, OEIS A058596.
-/

namespace OMAR1

open OMA.S_mo_492147
open scoped Topology

/-- Sun's binomial first moment along x = 1/(j+2), expressed as a derivative
of the unweighted generating function. -/
def H1 : Prop :=
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  ∀ j : ℝ, 8 < j →
    HasDerivAt F ((j * F j - 2*(j^2+j+1) *
      (∑' n : ℕ, (n:ℝ) * (a n (1/(j+2)) / j^n))) / (j*(j+1)*(j+2))) j

/-- The level-26 period parametrization on the increasing real branch.
The exponential coordinate makes reflection about a center r act by t ↦ -t. -/
def H2 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  ∀ r : ℝ, 0 < r →
    let X (t : ℝ) := J (r * Real.exp t)
    ContDiff ℝ 2 X ∧ (1 < 26*r^2 → 2 < X 0) ∧
    ∀ t : ℝ, 1 < 26*(r*Real.exp t)^2 → 8 < X t →
      HasDerivAt X (2*Real.pi*r * Real.exp t *
        (Real.sqrt ((X t+4)*((X t)^3-2*(X t)^2-15*X t-16))/(X t+2)) * F (X t)) t

/-- The degree-3 modular equation for the level-26 eta quotient, paired by Fricke reflection. -/
def H3 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let X (t : ℝ) := J (Real.sqrt (3/26) * Real.exp t)
  ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    (s+3)^4 + 8*p*(s+3)^2 - p*(p-4)^2 = 0

/-- The degree-5 modular equation for the level-26 eta quotient, paired by Fricke reflection. -/
def H4 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let X (t : ℝ) := J (Real.sqrt (5/26) * Real.exp t)
  ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    s^6 - 20*s^5 - 36*s^4*p + 150*s^4 + 20*s^3*p^2 + 520*s^3*p
      - 500*s^3 + 20*s^2*p^3 + 924*s^2*p^2 - 1880*s^2*p + 625*s^2
      + 520*s*p^3 - 1380*s*p^2 + 680*s*p - p^5 + 90*p^4 - 397*p^3
      + 540*p^2 - 196*p = 0

section

private lemma a_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ a n x := by
  unfold a
  positivity

private lemma a_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/8) (n : ℕ) :
    a n x ≤ (25 / 4 : ℝ) ^ n := by
  let b (i : ℕ) : ℝ := (1/4 : ℝ)^i * n.choose i
  have hchoose (r s : ℕ) : (r.choose s : ℝ) ≤ 2 ^ r := by
    exact_mod_cast Nat.choose_le_two_pow r s
  have hb : ∑ i ∈ Finset.range (n+1), b i = (5/4 : ℝ)^n := by
    have h := add_pow (1/4 : ℝ) 1 n
    norm_num only [one_pow, mul_one, show (1/4 : ℝ) + 1 = 5/4 by norm_num] at h
    exact h.symm
  have hterm (i j : ℕ) :
      (((n.choose i)^2 * (n.choose j)^2 * (i+j).choose i : ℕ) : ℝ) * x^(i+j)
          ≤ (2 : ℝ)^n * b i * (2^n * b j) := by
    push_cast
    have hsq (k : ℕ) : (n.choose k : ℝ)^2 ≤ 2^n * n.choose k := by
      rw [sq]; gcongr; exact hchoose n k
    calc
      _ ≤ (2^n * (n.choose i : ℝ)) * (2^n * n.choose j) * (2:ℝ)^(i+j) *
            (1/8 : ℝ)^(i+j) := by
              gcongr
              · exact hsq i
              · exact hsq j
              · exact hchoose _ _
      _ = _ := by
        rw [mul_assoc _ ((2:ℝ)^(i+j)), ← mul_pow,
          show (2:ℝ)*(1/8)=1/4 by norm_num, pow_add]
        dsimp [b]
        ring
  calc
    a n x ≤ ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        (2:ℝ)^n*b i*(2^n*b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (2^n * (5/4:ℝ)^n)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hb, sq]
    _ = _ := by rw [← mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
     
private lemma moments {j : ℝ} (hj : 8 < j) :
    Summable (fun n : ℕ => a n (1/(j+2))/j^n) ∧
    Summable (fun n : ℕ => (n:ℝ)*(a n (1/(j+2))/j^n)) ∧
    0 < ∑' n : ℕ, a n (1/(j+2))/j^n := by
  have hjpos : 0 < j := by linarith
  have hx : 0 ≤ 1/(j+2) := by positivity
  have hx' : 1/(j+2) ≤ (1/8 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  let r := (25 / 4 : ℝ)/j
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; rw [div_lt_iff₀ hjpos]; linarith
  have hn (n : ℕ) : 0 ≤ a n (1/(j+2))/j^n := by
    exact div_nonneg (a_nonneg hx n) (by positivity)
  have hle (n : ℕ) : a n (1/(j+2))/j^n ≤ r^n := by
    rw [show r^n = (25/4 : ℝ)^n / j^n from div_pow ..]
    exact div_le_div_of_nonneg_right (a_bound hx hx' n) (by positivity)
  have h0 := (summable_geometric_of_lt_one hr hr').of_nonneg_of_le hn hle
  refine ⟨h0, ?_, h0.tsum_pos hn 0 (by simp [a])⟩
  have h1 : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr')
  exact h1.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hn n))
    (fun n => mul_le_mul_of_nonneg_left (hle n) (Nat.cast_nonneg _))

private lemma second_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    iteratedDeriv 2 (fun t => f t * g t) 0 =
      iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 := by
  change iteratedDeriv 2 (f*g) 0 = _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one]
  ring

private lemma second_sub_value {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) :
    iteratedDeriv 2 (fun t => f t-c) 0 = iteratedDeriv 2 f 0 := by
  rw [iteratedDeriv_fun_sub hf.contDiffAt (contDiffAt_const (c := c))]
  simp [iteratedDeriv_const]

/-- Second-order contact of the symmetric pair X(t), X(-t) with a polynomial curve.
    U and V are the divided differences in the sum and the product of this pair. -/
private lemma swap_curvature {X U V : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (eqn : ∀ t, (X t + X (-t) - 2 * X 0) * U t +
        (X t * X (-t) - (X 0)^2) * V t = 0) :
    (U 0 + X 0 * V 0) * iteratedDeriv 2 X 0 = V 0 * (deriv X 0)^2 := by
  let Y (t : ℝ) := X (-t)
  let S (t : ℝ) := X t + Y t
  let P (t : ℝ) := X t * Y t
  have hY : ContDiff ℝ 2 Y := hX.comp (contDiff_id.neg)
  have hS : ContDiff ℝ 2 S := hX.add hY
  have hP : ContDiff ℝ 2 P := hX.mul hY
  have dx := (hX.differentiable (by norm_num)).differentiableAt (x := 0)
  have dy := (hY.differentiable (by norm_num)).differentiableAt (x := 0)
  have h0 : Y 0 = X 0 := by simp [Y]
  have h1 : deriv Y 0 = -deriv X 0 := by
    simpa [Y, iteratedDeriv_one] using iteratedDeriv_comp_neg 1 X 0
  have h2 : iteratedDeriv 2 Y 0 = iteratedDeriv 2 X 0 := by
    simp [Y, iteratedDeriv_comp_neg]
  have hs1 : deriv S 0 = 0 := by
    rw [show deriv S 0 = _ from deriv_fun_add dx dy, h1]; ring
  have hp1 : deriv P 0 = 0 := by
    rw [show deriv P 0 = _ from deriv_fun_mul dx dy, h1, h0]; ring
  have hs2 : iteratedDeriv 2 S 0 = 2*iteratedDeriv 2 X 0 := by
    rw [show iteratedDeriv 2 S 0 = _ from iteratedDeriv_fun_add hX.contDiffAt hY.contDiffAt, h2]
    ring
  have hp2 : iteratedDeriv 2 P 0 =
      2*X 0*iteratedDeriv 2 X 0 - 2*(deriv X 0)^2 := by
    rw [show iteratedDeriv 2 P 0 = _ from second_mul hX hY, h0, h1, h2]
    ring
  let A (t : ℝ) := S t - 2*X 0
  let B (t : ℝ) := P t - (X 0)^2
  have hA : ContDiff ℝ 2 A := hS.sub contDiff_const
  have hB : ContDiff ℝ 2 B := hP.sub contDiff_const
  have ha : A 0 = 0 := by dsimp [A,S]; rw [h0]; ring
  have hb : B 0 = 0 := by dsimp [B,P]; rw [h0]; ring
  have ha' : deriv A 0 = 0 := by simpa [A, deriv_sub_const] using hs1
  have hb' : deriv B 0 = 0 := by simpa [B, deriv_sub_const] using hp1
  have hfun : (fun t => A t * U t + B t * V t) = (fun _ => 0) := funext eqn
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) hfun
  change iteratedDeriv 2 (fun t => A t * U t + B t * V t) 0 =
      iteratedDeriv 2 (fun _ : ℝ => (0:ℝ)) 0 at h
  rw [iteratedDeriv_fun_add (hA.mul hU).contDiffAt (hB.mul hV).contDiffAt,
    second_mul hA hU, second_mul hB hV, ha, hb, ha', hb',
    show iteratedDeriv 2 A 0 = _ from second_sub_value hS (2*X 0),
    show iteratedDeriv 2 B 0 = _ from second_sub_value hP ((X 0)^2), hs2, hp2] at h
  norm_num [iteratedDeriv_const] at h
  linear_combination h / 2


set_option maxHeartbeats 1200000 in
/-- Diagonal root and second derivative from the degree-3 correspondence. -/
private lemma branch_three {X : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hpos : 2 < X 0)
    (heq : ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    (s+3)^4 + 8*p*(s+3)^2 - p*(p-4)^2 = 0) :
    X 0 = 9 ∧ iteratedDeriv 2 X 0 = (25/117:ℝ)*(deriv X 0)^2 := by
  let z := X 0
  have hz : 2 < z := hpos
  have hdiag := heq 0
  simp only [neg_zero] at hdiag
  have hfactor : (z-9)*((z+1)*(z^2+z+1)*(z^2+7*z+9)) = 0 := by
    dsimp [z]
    linear_combination -hdiag
  have hother : 0 < (z+1)*(z^2+z+1)*(z^2+7*z+9) := by positivity
  have hj : X 0 = 9 := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hother))
  refine ⟨hj, ?_⟩
  let S (t : ℝ) := X t + X (-t)
  let P (t : ℝ) := X t * X (-t)
  let U (t : ℝ) :=
    let s := S t
    let p := P t
    192*p + s*(8*p + s*(s+30) + 594) + 10800
  let V (t : ℝ) :=
    let p := P t
    p*(-p-73)-2401
  have hs : ContDiff ℝ 2 S := hX.add (hX.comp contDiff_id.neg)
  have hp : ContDiff ℝ 2 P := hX.mul (hX.comp contDiff_id.neg)
  have hu : ContDiff ℝ 2 U := by dsimp only [U]; fun_prop
  have hv : ContDiff ℝ 2 V := by dsimp only [V]; fun_prop
  have h := swap_curvature hX hu hv (by
    intro t
    rw [hj]
    dsimp [U,V,S,P]
    linear_combination heq t)
  have hu0 : U 0 = 64260 := by norm_num [U,S,P,hj]
  have hv0 : V 0 = -14875 := by norm_num [V,P,hj]
  rw [hj, hu0, hv0] at h
  linarith only [h]

set_option maxHeartbeats 1200000 in
/-- Diagonal root and second derivative from the degree-5 correspondence. -/
private lemma branch_five {X : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hpos : 2 < X 0)
    (heq : ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    s^6 - 20*s^5 - 36*s^4*p + 150*s^4 + 20*s^3*p^2 + 520*s^3*p
      - 500*s^3 + 20*s^2*p^3 + 924*s^2*p^2 - 1880*s^2*p + 625*s^2
      + 520*s*p^3 - 1380*s*p^2 + 680*s*p - p^5 + 90*p^4 - 397*p^3
      + 540*p^2 - 196*p = 0) :
    X 0 = 16 ∧ iteratedDeriv 2 X 0 = (233/2560:ℝ)*(deriv X 0)^2 := by
  let z := X 0
  have hz : 2 < z := hpos
  have hdiag := heq 0
  simp only [neg_zero] at hdiag
  have hfactor : (z-16)*(z^2*(z-1)*(z+2)^2*(z+3)^2*(z^2+7*z-4)) = 0 := by
    dsimp [z]
    linear_combination -hdiag
  have hz1 : 0 < z-1 := by linarith
  have hz2 : 0 < z^2+7*z-4 := by nlinarith [sq_nonneg z]
  have hother : 0 < z^2*(z-1)*(z+2)^2*(z+3)^2*(z^2+7*z-4) := by positivity
  have hj : X 0 = 16 := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hother))
  refine ⟨hj, ?_⟩
  let S (t : ℝ) := X t + X (-t)
  let P (t : ℝ) := X t * X (-t)
  let U (t : ℝ) :=
    let s := S t
    let p := P t
    1160*p^3 + 48668*p^2 - 706648*p + s*(20*p^3 + 1564*p^2 - 22104*p +
      s*(20*p^2 - 632*p + s*(-36*p + s*(s+12) + 534) + 16588) + 531441) + 17006112
  let V (t : ℝ) :=
    let p := P t
    p*(p*(p*(-p-166)-5773)+80028)-2125764
  have hs : ContDiff ℝ 2 S := hX.add (hX.comp contDiff_id.neg)
  have hp : ContDiff ℝ 2 P := hX.mul (hX.comp contDiff_id.neg)
  have hu : ContDiff ℝ 2 U := by dsimp only [U]; fun_prop
  have hv : ContDiff ℝ 2 V := by dsimp only [V]; fun_prop
  have h := swap_curvature hX hu hv (by
    intro t
    rw [hj]
    dsimp [U,V,S,P]
    linear_combination heq t)
  have hu0 : U 0 = 37295608896 := by norm_num [U,S,P,hj]
  have hv0 : V 0 = -7439963076 := by norm_num [V,P,hj]
  rw [hj, hu0, hv0] at h
  linarith only [h]

/-- Logarithmic derivative of the algebraic factor in the level-26 period equation. -/
private lemma factor_derivative {j L : ℝ} (hj : 0 < j)
    (hS : 0 < (j+4)*(j^3-2*j^2-15*j-16))
    (hL : 2*((j+4)*(j^3-2*j^2-15*j-16))*((j+2)*L+1) =
      (j+2)*((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15))) :
    HasDerivAt (fun z : ℝ => Real.sqrt ((z+4)*(z^3-2*z^2-15*z-16))/(z+2))
      (L*(Real.sqrt ((j+4)*(j^3-2*j^2-15*j-16))/(j+2))) j := by
  have hz := hasDerivAt_id j
  have hp : HasDerivAt (fun z : ℝ => (z+4)*(z^3-2*z^2-15*z-16))
      ((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15)) j := by
    refine ((hz.add_const 4).mul
      ((((hz.pow 3).sub ((hz.pow 2).const_mul 2)).sub (hz.const_mul 15)).sub_const 16)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  have hd := (hp.sqrt hS.ne').div (hz.add_const 2) (by dsimp; positivity)
  refine hd.congr_deriv ?_
  dsimp
  set S : ℝ := (j+4)*(j^3-2*j^2-15*j-16)
  set R : ℝ := j^3-2*j^2-15*j-16 + (j+4)*(3*j^2-4*j-15)
  have hr := Real.sq_sqrt hS.le
  have hrpos := Real.sqrt_pos.2 hS
  field_simp [ne_of_gt hrpos, show j+2 ≠ 0 by positivity]
  linear_combination -hL - (2*((j+2)*L+1))*hr

/-- Differentiate the period equation at a reflection center. The curvature
of the modular equation eliminates the second derivative of the Hauptmodul. -/
private lemma differentiate_period {F G X : ℝ → ℝ} {j d L C T : ℝ}
    (hX : X 0 = j) (hF : HasDerivAt F d j) (hG : HasDerivAt G (L * G j) j)
    (hpos : 0 < T * G j * F j)
    (hODE : ∀ᶠ t in 𝓝 0, HasDerivAt X (T * Real.exp t * G (X t) * F (X t)) t)
    (hcurv : iteratedDeriv 2 X 0 = C*(deriv X 0)^2) :
    T * G j * (d + (L-C)*F j) = -1 := by
  have hx : HasDerivAt X (T*G j*F j) 0 := by
    simpa only [Real.exp_zero, mul_one, hX] using hODE.self_of_nhds
  have hg := (show HasDerivAt G (L*G j) (X 0) from hX ▸ hG).comp 0 hx
  have hf := (show HasDerivAt F d (X 0) from hX ▸ hF).comp 0 hx
  have hdiff := (((Real.hasDerivAt_exp 0).const_mul T).mul hg).mul hf
  have heq : deriv X =ᶠ[𝓝 0] fun t => T * Real.exp t * G (X t) * F (X t) :=
    hODE.mono fun _ h => h.deriv
  have hsecond := heq.deriv_eq.trans hdiff.deriv
  simp only [Pi.mul_apply, Function.comp_apply, hX, Real.exp_zero, mul_one] at hsecond
  rw [show iteratedDeriv 2 X 0 = deriv (deriv X) 0 by
    rw [show (2:ℕ)=1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one], hx.deriv] at hcurv
  have hzero : (T*G j*F j) * (T*G j*(d+(L-C)*F j) + 1) = 0 := by
    linear_combination hcurv - hsecond
  have h := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
  linarith

/-- Assemble the two moments with their numerical weights. -/
private lemma weighted_sum {j w b F K V : ℝ}
    (hF : HasSum (fun n : ℕ => a n (1/(j+2)) / j^n) F)
    (hK : HasSum (fun n : ℕ => (n:ℝ)*(a n (1/(j+2)) / j^n)) K)
    (hval : w*K + b*F = V) :
    HasSum (fun n : ℕ => (w*(n:ℝ)+b)*a n (1/(j+2))/j^n) V := by
  rw [← hval]
  apply ((hK.mul_left w).add (hF.mul_left b)).congr_fun
  intro n
  change _ = w*((n:ℝ)*(a n (1/(j+2))/j^n)) + b*(a n (1/(j+2))/j^n)
  ring

private lemma eliminate_moments {w b A B D L C f k : ℝ} (hB : B ≠ 0) (hD : D ≠ 0)
    (hperiod : D*((A*f-k)/B + (L-C)*f) = -1)
    (hcancel : w*A+b+w*B*(L-C) = 0) : w*k+b*f = w*B/D := by
  apply (eq_div_iff hD).2
  have h : D*(A*f-k+B*(L-C)*f) = -B := by
    calc
      _ = (D*((A*f-k)/B+(L-C)*f))*B := by field_simp
      _ = -B := by rw [hperiod]; ring
  linear_combination (D*f)*hcancel - w*h

/-- Evaluate a linear combination once its coefficient of the period vanishes. -/
private lemma at_center {X : ℝ → ℝ} {j w b r L C : ℝ} (hMoment : H1)
    (hj : 8 < j) (hr : 0 < r) (hr' : 1 < 26*r^2) (hX : ContDiff ℝ 2 X)
    (hj0 : X 0 = j) (hc : iteratedDeriv 2 X 0 = C*(deriv X 0)^2)
    (hODE : ∀ t : ℝ, 1 < 26*(r*Real.exp t)^2 → 8 < X t →
      HasDerivAt X (2*Real.pi*r * Real.exp t *
        (Real.sqrt ((X t+4)*((X t)^3-2*(X t)^2-15*X t-16))/(X t+2)) *
        (∑' n : ℕ, a n (1/(X t+2)) / (X t)^n)) t)
    (hS : 0 < (j+4)*(j^3-2*j^2-15*j-16))
    (hL : 2*((j+4)*(j^3-2*j^2-15*j-16))*((j+2)*L+1) =
      (j+2)*((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15)))
    (hcancel : w*(j/(2*(j^2+j+1)))+b+w*(j*(j+1)*(j+2)/(2*(j^2+j+1)))*(L-C) = 0) :
    HasSum (fun n : ℕ => (w*(n:ℝ)+b)*a n (1/(j+2))/j^n)
      (w*(j*(j+1)*(j+2)/(2*(j^2+j+1))) /
        (2*Real.pi*r*(Real.sqrt ((j+4)*(j^3-2*j^2-15*j-16))/(j+2)))) := by
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  let K := ∑' n : ℕ, (n:ℝ) * (a n (1/(j+2))/j^n)
  let A := j/(2*(j^2+j+1))
  let B := j*(j+1)*(j+2)/(2*(j^2+j+1))
  let G (z : ℝ) := Real.sqrt ((z+4)*(z^3-2*z^2-15*z-16))/(z+2)
  have hjpos : 0 < j := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hG : 0 < G j := div_pos (Real.sqrt_pos.2 hS) (by positivity)
  obtain ⟨h0, h1, hfpos⟩ := moments hj
  have hF : HasDerivAt F ((A*F j-K)/B) j := by
    apply (hMoment j hj).congr_deriv
    dsimp only [A, B]
    change (j*F j-2*(j^2+j+1)*K)/(j*(j+1)*(j+2)) = _
    field_simp [show j^2+j+1 ≠ 0 by positivity, ne_of_gt hjpos,
      show j+1 ≠ 0 by positivity, show j+2 ≠ 0 by positivity]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 8 < X t :=
    Filter.Tendsto.eventually_const_lt (hj0 ▸ hj) hX.continuous.continuousAt
  have hbranch : ∀ᶠ t : ℝ in 𝓝 0, 1 < 26*(r*Real.exp t)^2 := by
    have hc' : ContinuousAt (fun t : ℝ => 26*(r*Real.exp t)^2) 0 := by fun_prop
    apply Filter.Tendsto.eventually_const_lt _ hc'
    simpa using hr'
  have hperiod := differentiate_period (G := G) (C := C) hj0 hF
    (factor_derivative hjpos hS hL) (mul_pos (mul_pos (by positivity) hG) hfpos)
    (hbranch.and hnear |>.mono (fun t ht => hODE t ht.1 ht.2)) hc
  exact weighted_sum h0.hasSum h1.hasSum (eliminate_moments hB.ne'
    (ne_of_gt (mul_pos (by positivity) hG)) hperiod hcancel)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492147.main := by
  intro hMoment hParam hThree hFive
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  constructor
  · let r := Real.sqrt (3/26)
    let X (t : ℝ) := J (r * Real.exp t)
    have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
    have hr2 : r^2 = 3/26 := Real.sq_sqrt (by norm_num)
    have hr' : 1 < 26*r^2 := by rw [hr2]; norm_num
    obtain ⟨hX, hpos, hODE⟩ := hParam r hr
    obtain ⟨hval, hc⟩ := branch_three (X := X) hX (hpos hr') hThree
    have hsum := at_center (w := 7) (b := 1) (L := 51/286) hMoment
      (by norm_num) hr hr' hX hval hc hODE (by norm_num) (by norm_num) (by norm_num)
    convert hsum using 1
    · norm_num
    · have hrad : r * Real.sqrt 5408 = 4 * Real.sqrt 39 := by
        change Real.sqrt (3/26) * Real.sqrt 5408 = _
        rw [← Real.sqrt_mul (by norm_num), show (3/26:ℝ)*5408=4^2*39 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
      rw [show 2*Real.pi*r*(Real.sqrt 5408/11) =
          (2/11:ℝ)*Real.pi*(4*Real.sqrt 39) by rw [← hrad]; ring]
      field_simp
      ring
  · let r := Real.sqrt (5/26)
    let X (t : ℝ) := J (r * Real.exp t)
    have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
    have hr2 : r^2 = 5/26 := Real.sq_sqrt (by norm_num)
    have hr' : 1 < 26*r^2 := by rw [hr2]; norm_num
    obtain ⟨hX, hpos, hODE⟩ := hParam r hr
    obtain ⟨hval, hc⟩ := branch_five (X := X) hX (hpos hr') hFive
    have hsum := at_center (w := 1365) (b := 181) (L := 1681/23040) hMoment
      (by norm_num) hr hr' hX hval hc hODE (by norm_num) (by norm_num) (by norm_num)
    convert hsum using 1
    · norm_num
    · have hrad : r * Real.sqrt 66560 = 80 * Real.sqrt 2 := by
        change Real.sqrt (5/26) * Real.sqrt 66560 = _
        rw [← Real.sqrt_mul (by norm_num), show (5/26:ℝ)*66560=80^2*2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
      rw [show 2*Real.pi*r*(Real.sqrt 66560/18) =
          (2/18:ℝ)*Real.pi*(80*Real.sqrt 2) by rw [← hrad]; ring]
      field_simp
      ring

end OMAR1


section

/-!
# A period formula for the level-26 eta quotient (mo-492147.R1.H2)

Apache-2.0. Adapted sources are cited with their revisions below.
The product estimates and reduction to a squared identity come from PR 249126
(https://github.com/lefttosolve2/open-math-agents/pull/249126). We use the
binomial expansion from H1 and the unreflected modular equation from H3.

We represent the period by a two-angle average, differentiate under the integral
and certify the third-order equation by two exact angular derivatives. Its first
integral gives the second-order relation in the reciprocal coordinate.
Compatibility with tripling makes the normalized derivative ratio constant
under s ↦ 3s. Its limit at infinity fixes that ratio. A separate sign argument
selects the positive branch of the original derivative formula.
-/

namespace OMAR1H2R1

open OMA.S_mo_492147
open scoped Topology ContDiff

private noncomputable def p (n : ℕ) (s : ℝ) : ℝ := Real.exp (-s) ^ (n + 1)

private theorem p_pos (n : ℕ) (s : ℝ) : 0 < p n s := pow_pos (Real.exp_pos _) _

private theorem p_eq (n : ℕ) (s : ℝ) : p n s = Real.exp (-s * (n + 1 : ℕ)) := by
  rw [p, mul_comm, Real.exp_nat_mul]

private noncomputable def factor (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 1 else (1 + p n s) ^ 2

private noncomputable def logFactor (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else 2 * Real.log (1 + p n s)

/-- Summand of the logarithmic derivative of the level-26 product. -/
private noncomputable def slope (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else -2 * ((n + 1 : ℕ) : ℝ) * p n s / (1 + p n s)

private noncomputable def curvature (n : ℕ) (s : ℝ) : ℝ :=
  if 13 ∣ n + 1 then 0 else 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * p n s / (1 + p n s) ^ 2

/-- The level-26 product with the real variable normalized to `s = 2πy`. -/
private noncomputable def A (s : ℝ) : ℝ := Real.exp s * ∏' n : ℕ, factor n s

/-- The level-26 period coordinate in the normalized real variable. -/
private noncomputable def J (s : ℝ) : ℝ := A s - 2 + 1 / A s

private theorem hasDerivAt_p (n : ℕ) (s : ℝ) :
    HasDerivAt (p n) (-((n + 1 : ℕ) : ℝ) * p n s) s := by
  rw [show p n = fun x => Real.exp (-x * (n + 1 : ℕ)) from funext (p_eq n)]
  have hd := (hasDerivAt_id s).neg.mul_const ((n + 1 : ℕ) : ℝ)
  change HasDerivAt (fun x : ℝ => -x * (n + 1 : ℕ)) (-1 * (n + 1 : ℕ)) s at hd
  rw [show -((n + 1 : ℕ) : ℝ) * Real.exp (-s * (n + 1 : ℕ)) =
    Real.exp (-s * (n + 1 : ℕ)) * (-1 * (n + 1 : ℕ)) by ring]
  exact hd.exp

private theorem hasDerivAt_logFactor (n : ℕ) (s : ℝ) :
    HasDerivAt (logFactor n) (slope n s) s := by
  by_cases hn : 13 ∣ n + 1
  · rw [show logFactor n = fun _ => 0 from funext (fun z => if_pos hn), slope, if_pos hn]
    exact hasDerivAt_const s 0
  · rw [show logFactor n = fun z => 2 * Real.log (1 + p n z) from
      funext (fun z => if_neg hn), slope, if_neg hn]
    have hp : 0 < 1 + p n s := by linarith [p_pos n s]
    let k : ℝ := (n + 1 : ℕ)
    change HasDerivAt _ (-2 * k * p n s / (1 + p n s)) s
    rw [show -2 * k * p n s / (1 + p n s) = 2 * (-k * p n s / (1 + p n s)) by ring]
    exact ((((hasDerivAt_p n s).const_add 1).log hp.ne').const_mul 2)

private theorem hasDerivAt_slope (n : ℕ) (s : ℝ) :
    HasDerivAt (slope n) (curvature n s) s := by
  by_cases hn : 13 ∣ n + 1
  · rw [show slope n = fun _ => 0 from funext (fun z => if_pos hn), curvature, if_pos hn]
    exact hasDerivAt_const s 0
  · rw [show slope n = fun z => -2 * ((n + 1 : ℕ) : ℝ) * p n z / (1 + p n z) from
      funext (fun z => if_neg hn), curvature, if_neg hn]
    have hp : 0 < 1 + p n s := by linarith [p_pos n s]
    have hd := ((hasDerivAt_p n s).const_mul (-2 * ((n + 1 : ℕ) : ℝ))).fun_div
      ((hasDerivAt_p n s).const_add 1) hp.ne'
    let k : ℝ := (n + 1 : ℕ)
    change HasDerivAt _ (2 * k ^ 2 * p n s / (1 + p n s) ^ 2) s
    rw [show 2 * k ^ 2 * p n s / (1 + p n s) ^ 2 =
      ((-2 * k * (-k * p n s)) * (1 + p n s) -
        (-2 * k * p n s) * (-k * p n s)) / (1 + p n s) ^ 2 by ring]
    exact hd

private theorem majorant_summable (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => 2 * ((n + 1 : ℕ) : ℝ) ^ k * p n s) := by
  simp only [p_eq, mul_assoc]
  exact ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hs)).mul_left 2

private theorem p_le (n : ℕ) {b s : ℝ} (h : b ≤ s) : p n s ≤ p n b := by
  simp only [p_eq, Real.exp_le_exp]
  gcongr

private theorem norm_logFactor_le (n : ℕ) (s : ℝ) : ‖logFactor n s‖ ≤ 2 * p n s := by
  unfold logFactor
  split_ifs
  · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p_pos n s).le)
  · have hp := (p_pos n s).le
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + p n s by positivity)
    linarith

private theorem norm_slope_le (n : ℕ) {b s : ℝ} (h : b ≤ s) :
    ‖slope n s‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 1 * p n b := by
  have hp := p_pos n s
  have hb := p_pos n b
  unfold slope
  split_ifs
  · simp only [norm_zero]; positivity
  · rw [show -2 * ((n + 1 : ℕ) : ℝ) * p n s = -(2 * (n + 1 : ℕ) * p n s) by ring,
      neg_div, norm_neg, Real.norm_of_nonneg (by positivity), pow_one]
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (p_le n h) (by positivity))

private theorem norm_curvature_le (n : ℕ) {b s : ℝ} (h : b ≤ s) :
    ‖curvature n s‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * p n b := by
  have hp := p_pos n s
  have hb := p_pos n b
  unfold curvature
  split_ifs
  · simp only [norm_zero]; positivity
  · rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by nlinarith [sq_nonneg (p n s)])).trans
      (mul_le_mul_of_nonneg_left (p_le n h) (by positivity))

private theorem logFactor_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun n => logFactor n s) :=
  .of_norm_bounded (by simpa only [pow_zero, mul_one] using majorant_summable 0 hs)
    (fun n => norm_logFactor_le n s)

private theorem logSeries_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun z => ∑' n, logFactor n z) (∑' n, slope n s) s := by
  have hb : 0 < s / 2 := by positivity
  have hmem : s ∈ Set.Ioi (s / 2) := by exact (half_lt_self hs)
  exact hasDerivAt_tsum_of_isPreconnected (majorant_summable 1 hb) isOpen_Ioi
    (convex_Ioi _).isPreconnected (fun n z _ => hasDerivAt_logFactor n z)
    (fun n _ hz => norm_slope_le n (le_of_lt hz)) hmem (logFactor_summable hs) hmem

private theorem slopeSeries_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun z => ∑' n, slope n z) (∑' n, curvature n s) s := by
  have hb : 0 < s / 2 := by positivity
  have hmem : s ∈ Set.Ioi (s / 2) := by exact (half_lt_self hs)
  exact hasDerivAt_tsum_of_isPreconnected (majorant_summable 2 hb) isOpen_Ioi
    (convex_Ioi _).isPreconnected (fun n z _ => hasDerivAt_slope n z)
    (fun n _ hz => norm_curvature_le n (le_of_lt hz)) hmem
    (.of_norm_bounded (majorant_summable 1 hs) (fun n => norm_slope_le n le_rfl)) hmem

private theorem curvature_continuous (n : ℕ) : Continuous (curvature n) := by
  unfold curvature
  split_ifs
  · exact continuous_const
  · unfold p
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity

private theorem logSeries_smooth : ContDiffOn ℝ 2 (fun s => ∑' n, logFactor n s) (Set.Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hs => (logSeries_deriv hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have h : ContDiffOn ℝ 1 (fun s => ∑' n, slope n s) (Set.Ioi 0) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hs => (slopeSeries_deriv hs).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    intro s hs
    have hcongr : deriv (fun s => ∑' n, slope n s) =ᶠ[𝓝 s] fun s => ∑' n, curvature n s := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx using (slopeSeries_deriv hx).deriv
    have hu := tendstoUniformlyOn_tsum (majorant_summable 2 (half_pos hs))
      (fun n x (hx : x ∈ Set.Ioi (s / 2)) => norm_curvature_le n (le_of_lt hx))
    have hcont := hu.continuousOn (Filter.Eventually.of_forall (fun f : Finset ℕ =>
      continuousOn_finsetSum f fun n _ => (curvature_continuous n).continuousOn)).frequently
    have hm : s ∈ Set.Ioi (s / 2) := half_lt_self (show 0 < s from hs)
    exact (((hcont s hm).continuousAt (isOpen_Ioi.mem_nhds hm)).congr_of_eventuallyEq
      hcongr).continuousWithinAt
  exact h.congr fun _ hs => (logSeries_deriv hs).deriv

private theorem factor_one_le (n : ℕ) (s : ℝ) : 1 ≤ factor n s := by
  unfold factor
  split_ifs
  · exact le_rfl
  · nlinarith [p_pos n s, sq_nonneg (p n s)]

private theorem factor_log (n : ℕ) (s : ℝ) : Real.log (factor n s) = logFactor n s := by
  simp only [factor, logFactor]
  split_ifs
  · exact Real.log_one
  · rw [Real.log_pow]
    norm_num

private theorem factor_product {s : ℝ} (hs : 0 < s) :
    HasProd (fun n => factor n s) (Real.exp (∑' n, logFactor n s)) :=
  Real.hasProd_of_hasSum_log (fun n => zero_lt_one.trans_le (factor_one_le n s))
    (by simpa only [factor_log] using (logFactor_summable hs).hasSum)

private theorem A_exp {s : ℝ} (hs : 0 < s) : A s = Real.exp (s + ∑' n, logFactor n s) := by
  rw [A, (factor_product hs).tprod_eq, Real.exp_add]

private theorem four_le_A {s : ℝ} (hs : 0 < s) : 4 ≤ A s := by
  have hl : logFactor 0 s ≤ ∑' n, logFactor n s :=
    (logFactor_summable hs).le_tsum 0 fun n _ => by
      rw [← factor_log]
      exact Real.log_nonneg (factor_one_le n s)
  have hf := Real.exp_monotone hl
  rw [← factor_log, Real.exp_log (zero_lt_one.trans_le (factor_one_le 0 s)),
    ← (factor_product hs).tprod_eq] at hf
  have hb : Real.exp s * factor 0 s ≤ A s :=
    mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
  have hzero : factor 0 s = (1 + Real.exp (-s)) ^ 2 := by norm_num [factor, p]
  rw [hzero] at hb
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq := mul_nonneg (Real.exp_pos s).le (sq_nonneg (1 - Real.exp (-s)))
  nlinarith [hb, he]

private theorem two_lt_J {s : ℝ} (hs : 0 < s) : 2 < J s := by
  have ha := four_le_A hs
  have hi : 0 < 1 / A s := one_div_pos.mpr (by linarith)
  unfold J
  linarith

private theorem smooth_J : ContDiffOn ℝ 2 J (Set.Ioi 0) := by
  have hA : ContDiffOn ℝ 2 A (Set.Ioi 0) :=
    ((contDiff_id.contDiffOn.add logSeries_smooth).exp).congr fun _ hs => A_exp hs
  have hi := hA.inv fun s hs => ne_of_gt (show 0 < A s by linarith [four_le_A hs])
  change ContDiffOn ℝ 2 (fun x => A x - 2 + 1 / A x) (Set.Ioi 0)
  simpa only [one_div, Pi.inv_apply] using (hA.sub (contDiffOn_const (c := (2 : ℝ)))).add hi

private theorem J_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt J ((A s - 1 / A s) * (1 + ∑' n, slope n s)) s := by
  have he := ((hasDerivAt_id s).add (logSeries_deriv hs)).exp
  change HasDerivAt (fun z => Real.exp (z + ∑' n, logFactor n z))
    (Real.exp (s + ∑' n, logFactor n s) * (1 + ∑' n, slope n s)) s at he
  have hc : A =ᶠ[𝓝 s] fun z => Real.exp (z + ∑' n, logFactor n z) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with z hz using A_exp hz
  rw [← A_exp hs] at he
  have hA := he.congr_of_eventuallyEq hc
  have ha : A s ≠ 0 := ne_of_gt (by linarith [four_le_A hs])
  have hj := (hA.sub_const 2).add (hA.inv ha)
  have hfun : (fun x => A x - 2) + A⁻¹ = J := by
    funext z
    simp only [J, one_div, Pi.add_apply, Pi.inv_apply]
  rw [hfun] at hj
  let d : ℝ := 1 + ∑' n, slope n s
  change HasDerivAt J ((A s - 1 / A s) * d) s
  rw [show (A s - 1 / A s) * d = A s * d + -(A s * d) / A s ^ 2 by
    field_simp [ha]; ring]
  exact hj

private def radicand (j : ℝ) : ℝ := (j + 4) * (j ^ 3 - 2 * j ^ 2 - 15 * j - 16)

private noncomputable def periodSeries (j : ℝ) : ℝ :=
  ∑' n : ℕ, a n (1 / (j + 2)) / j ^ n

private noncomputable def period (j : ℝ) : ℝ :=
  Real.sqrt (radicand j) / (j + 2) * periodSeries j

private theorem radicand_nonneg {j : ℝ} (hj : 8 < j) : 0 ≤ radicand j := by
  have hu : 0 ≤ j - 8 := by linarith
  unfold radicand
  rw [show j ^ 3 - 2 * j ^ 2 - 15 * j - 16 =
    (j - 8) ^ 3 + 22 * (j - 8) ^ 2 + 145 * (j - 8) + 248 by ring]
  exact mul_nonneg (by linarith) (by positivity)

private theorem periodSeries_nonneg {j : ℝ} (hj : 8 < j) : 0 ≤ periodSeries j := by
  have hj' : 0 < j := by linarith
  have hd : 0 < j + 2 := by positivity
  unfold periodSeries
  apply tsum_nonneg
  intro n
  unfold a
  positivity

/-- Squared modular identity, with the radical and branch sign removed. -/
def H1 : Prop := ∀ s : ℝ, 0 < s → 1 < 26 * (s / (2 * Real.pi)) ^ 2 → 8 < J s →
  ((A s - 1 / A s) * (1 + ∑' n, slope n s) * (J s + 2)) ^ 2 =
    radicand (J s) * periodSeries (J s) ^ 2

/-- The Lambert-series factor is nonnegative on the stated real branch. -/
def H2 : Prop := ∀ s : ℝ, 0 < s → 1 < 26 * (s / (2 * Real.pi)) ^ 2 → 8 < J s →
  0 ≤ 1 + ∑' n, slope n s

theorem modular_identity (hmag : H1) (hsign : H2) {s : ℝ} (hs : 0 < s)
    (hb : 1 < 26 * (s / (2 * Real.pi)) ^ 2) (hj : 8 < J s) :
    (A s - 1 / A s) * (1 + ∑' n, slope n s) = period (J s) := by
  have ha := four_le_A hs
  have ha' : 0 < A s := by linarith
  have hinv : 1 / A s ≤ 1 := (div_le_one ha').mpr (by linarith)
  have hd : 0 < J s + 2 := by linarith
  have hl : 0 ≤ (A s - 1 / A s) * (1 + ∑' n, slope n s) * (J s + 2) :=
    mul_nonneg (mul_nonneg (by linarith) (hsign s hs hb hj)) hd.le
  have hr : 0 ≤ Real.sqrt (radicand (J s)) * periodSeries (J s) :=
    mul_nonneg (Real.sqrt_nonneg _) (periodSeries_nonneg hj)
  have ht := hmag s hs hb hj
  rw [← Real.sq_sqrt (radicand_nonneg hj), ← mul_pow] at ht
  have he := (sq_eq_sq₀ hl hr).mp ht
  unfold period
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hd.ne').mpr he

private noncomputable def originalJ (y : ℝ) : ℝ :=
  let q := Real.exp (-2 * Real.pi * y)
  let c := Real.exp (2 * Real.pi * y) *
    ∏' n : ℕ, (if 13 ∣ n + 1 then 1 else (1 + q ^ (n + 1)) ^ 2)
  c - 2 + 1 / c

private theorem originalJ_eq (y : ℝ) : originalJ y = J (2 * Real.pi * y) := by
  unfold originalJ J A factor p
  rw [show -2 * Real.pi * y = -(2 * Real.pi * y) by ring]

theorem main : H1 → H2 → OMAR1.H2 := by
  intro hmag hsign r hr
  let X (t : ℝ) := originalJ (r * Real.exp t)
  let c (t : ℝ) := 2 * Real.pi * (r * Real.exp t)
  have hc (t : ℝ) : 0 < c t := by dsimp [c]; positivity
  have hX : X = J ∘ c := funext fun t => originalJ_eq (r * Real.exp t)
  change ContDiff ℝ 2 X ∧ (1 < 26 * r ^ 2 → 2 < X 0) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]
    exact smooth_J.comp_contDiff (by dsimp [c]; fun_prop) hc
  · intro _
    rw [hX]
    exact two_lt_J (hc 0)
  · intro t hbranch hj
    change 8 < X t at hj
    have hbranch' : 1 < 26 * (c t / (2 * Real.pi)) ^ 2 := by
      have he : c t / (2 * Real.pi) = r * Real.exp t := by
        dsimp [c]
        field_simp [Real.pi_ne_zero]
      rwa [he]
    rw [hX] at hj
    have hd := ((Real.hasDerivAt_exp t).const_mul r).const_mul (2 * Real.pi)
    have h := (J_deriv (hc t)).comp t hd
    rw [modular_identity hmag hsign (hc t) hbranch' hj, ← hX] at h
    change HasDerivAt X (2 * Real.pi * r * Real.exp t *
      (Real.sqrt ((X t + 4) * ((X t) ^ 3 - 2 * (X t) ^ 2 - 15 * X t - 16)) / (X t + 2)) *
        (∑' n : ℕ, a n (1 / (X t + 2)) / (X t) ^ n)) t
    rw [hX]
    rw [hX] at h
    unfold period radicand periodSeries at h
    simpa only [Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using h

end OMAR1H2R1

-- Source above (adapted, Apache-2.0): https://github.com/lefttosolve2/open-math-agents/blob/2197a4ba7889fe32caec02073bafed9511869f13/reductions/mo-492147.R1.H2.R1.lean
-- Added below: a proof of strict Lambert positivity and the conditional consequence.
namespace OMAR1H2R1

open scoped Topology

private theorem log_three_lt_branch {s : ℝ}
    (hs : 0 < s) (hb : 1 < 26 * (s / (2 * Real.pi)) ^ 2) :
    Real.log 3 < s := by
  have hp := Real.pi_gt_three
  have hs' : (9 : ℝ) / 8 < s := by
    by_contra! h
    have hlo : 0 ≤ s / (2 * Real.pi) := by positivity
    have hhi : s / (2 * Real.pi) ≤ 3 / 16 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (add_nonneg hlo
      (by norm_num : (0 : ℝ) ≤ 3 / 16))]
  refine lt_trans ((Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)).2 ?_) hs'
  rw [show (9 : ℝ) / 8 = 1 + 1 / 8 by norm_num, Real.exp_add]
  have he : (8 : ℝ) / 3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hf := Real.add_one_le_exp (1 / 8)
  nlinarith [mul_pos (sub_pos.mpr he) (Real.exp_pos (1 / 8))]

private theorem anchor_bound : A (Real.log 3) < 9 := by
  have ha : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
  have hgeom : HasSum (fun n : ℕ => (2 : ℝ) * p n (Real.log 3)) 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 : ℝ) / 3 < 1)).mul_right (1 / 3) |>.mul_left 2
    norm_num [p, hq, pow_succ] at hg ⊢
    exact hg
  have hsum : (∑' n, logFactor n (Real.log 3)) ≤ 1 := by
    refine le_trans ((logFactor_summable ha).tsum_le_tsum
      (fun n => (le_abs_self (logFactor n (Real.log 3))).trans (norm_logFactor_le n (Real.log 3))) hgeom.summable)
      hgeom.tsum_eq.le
  rw [A_exp ha, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.exp_le_exp.mpr hsum, Real.exp_one_lt_d9]

private theorem slope_sum_mono :
    MonotoneOn (fun z : ℝ => ∑' n, slope n z) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun z hz => (slopeSeries_deriv (show 0 < z from hz)).continuousAt.continuousWithinAt)
    (fun z hz => (slopeSeries_deriv (show 0 < z from interior_subset hz)).differentiableAt.differentiableWithinAt)
    ?_
  intro z hz
  rw [(slopeSeries_deriv (show 0 < z from interior_subset hz)).deriv]
  apply tsum_nonneg
  intro n
  have hp := p_pos n z
  unfold curvature
  split_ifs <;> positivity

/-- Strict sign, independently of the squared period identity. -/
theorem lambert_strict {s : ℝ} (hs : 0 < s)
    (hb : 1 < 26 * (s / (2 * Real.pi)) ^ 2) (hj : 8 < J s) :
    0 < 1 + ∑' n, slope n s := by
  by_contra! h
  have ha : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have has := (log_three_lt_branch hs hb).le
  let L (x : ℝ) := x + ∑' n, logFactor n x
  have hd (x : ℝ) (hx : x ∈ Set.Icc (Real.log 3) s) :
      HasDerivAt L (1 + ∑' n, slope n x) x :=
    (hasDerivAt_id x).add (logSeries_deriv (ha.trans_le hx.1))
  have hanti : AntitoneOn L (Set.Icc (Real.log 3) s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Icc (Real.log 3) s := interior_subset hx
    rw [(hd x hx').deriv]
    have ht := slope_sum_mono
      (show x ∈ Set.Ioi (0 : ℝ) from ha.trans_le hx'.1)
      (show s ∈ Set.Ioi (0 : ℝ) from hs) hx'.2
    linarith
  have hA : A s ≤ A (Real.log 3) := by
    rw [A_exp hs, A_exp ha]
    exact Real.exp_le_exp.mpr (hanti ⟨le_rfl, has⟩ ⟨has, le_rfl⟩ has)
  have h4 := four_le_A hs
  have hi : 1 / A s ≤ 1 := (div_le_one (by linarith : 0 < A s)).mpr (by linarith)
  unfold J at hj
  linarith [anchor_bound]

theorem lambert_sign : H2 := by
  intro s hs hb hj
  exact (lambert_strict hs hb hj).le

theorem reduce_to_squared_identity : H1 → OMAR1.H2 :=
  fun h => main h lambert_sign


end OMAR1H2R1

-- Moments

namespace SunAverage
noncomputable section
open Finset MeasureTheory
open scoped Real

def wave (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
theorem wn (a : ℝ) : wave a ≠ 0 := Complex.exp_ne_zero _
theorem wc : Continuous wave := by unfold wave; fun_prop

def avg (f : ℝ → ℂ) := (∫ x in (0:ℝ)..(2*Real.pi), f x) / (2*Real.pi : ℂ)

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) (hc : ∀ i, Continuous (f i)) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _),
    Finset.sum_div]

theorem avg_mul (c : ℂ) (f : ℝ → ℂ) :
    avg (fun t => c * f t) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_wave (i j : ℕ) :
    avg (fun t => wave t ^ i / wave t ^ j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    simp only [avg, div_self (pow_ne_zero _ (wn _)), intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact div_self (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · let c : ℂ := ((i : ℂ) - j) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    have he (t : ℝ) : wave t ^ i / wave t ^ j = Complex.exp (c * (t : ℂ)) := by
      rw [wave, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      unfold c; congr 1; ring
    have he' : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← he, wave, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
      simp
    unfold avg
    simp_rw [he]
    rw [integral_exp_mul_complex hc, he']
    simp

theorem avg_binom (m j : ℕ) :
    avg (fun a => (1 + wave a ^ 2) ^ m / (wave a ^ 2)^j) = (m.choose j : ℂ) := by
  have he (a : ℝ) :
      (1 + wave a ^ 2) ^ m / (wave a ^ 2)^j =
      ∑ i ∈ range (m+1), (m.choose i : ℂ) * (wave a ^ (2*i) / wave a ^ (2*j)) := by
    rw [add_comm, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [pow_mul, pow_mul, one_pow]; ring
  simp_rw [he]
  rw [avg_sum _ (fun i a => (m.choose i : ℂ) * (wave a ^ (2*i) / wave a ^ (2*j)))
    (by intro i; unfold wave; fun_prop (disch := intro x; exact pow_ne_zero _ (wn _)))]
  simp_rw [avg_mul, avg_wave, Nat.mul_left_cancel_iff (by norm_num : 0 < (2:ℕ))]
  by_cases h : j ≤ m
  · simp [mul_ite, Nat.lt_succ_of_le h]
  · have hj : m < j := by omega
    rw [Nat.choose_eq_zero_of_lt hj]
    simp [mul_ite, show ¬j < m+1 by omega]

theorem avg_pair (k : ℕ) (c : ℂ) :
    avg (fun b => (1 + c * wave b) ^ k * (1 + c / wave b)^k) =
      ∑ i ∈ range (k+1), (k.choose i : ℂ)^2 * c^(2*i) := by
  let d (i j : ℕ) := (k.choose i : ℂ) * (k.choose j : ℂ) * c^(i+j)
  have he (b : ℝ) : (1 + c * wave b) ^ k * (1 + c / wave b)^k =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), d i j * (wave b^i / wave b^j) := by
    rw [add_comm 1, add_comm 1, add_pow, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold d
    rw [one_pow, one_pow, mul_pow, div_pow, pow_add]; ring
  simp_rw [he]
  have hc (i j : ℕ) : Continuous (fun b => d i j * (wave b^i / wave b^j)) := by
    unfold wave; fun_prop (disch := intro x; exact pow_ne_zero _ (wn _))
  rw [avg_sum _ (fun i b => ∑ j ∈ range (k+1), d i j * (wave b^i / wave b^j))
    (fun i => continuous_finsetSum _ fun j _ => hc i j)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [avg_sum _ (fun j b => d i j * (wave b^i / wave b^j)) (hc i)]
  simp_rw [avg_mul, avg_wave]
  simp [mul_ite, hi, d, two_mul, sq]

def u (a : ℝ) := 4 * Real.cos a ^ 2
def v (a b : ℝ) := 4 * Real.cos a * Real.cos b

theorem cos_wave (a : ℝ) : (2:ℂ) * (Real.cos a : ℂ) = wave a + (wave a)⁻¹ := by
  rw [Complex.ofReal_cos, Complex.cos, wave, ← Complex.exp_neg]
  ring

theorem u_eq (a : ℝ) : (u a : ℂ) = (1 + wave a ^ 2)^2 / wave a ^ 2 := by
  unfold u
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [show (4:ℂ) * (Real.cos a : ℂ)^2 = (2 * (Real.cos a : ℂ))^2 by ring, cos_wave]
  field_simp [wn]; ring

theorem uv_eq (a b : ℝ) : ((u a + v a b : ℝ) : ℂ) =
    (1 + wave a^2) * (1 + (wave a)⁻¹ * wave b) * (1 + (wave a)⁻¹ / wave b) := by
  rw [Complex.ofReal_add, u_eq]
  unfold v
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show (4:ℂ) * (Real.cos a : ℂ) * (Real.cos b : ℂ) =
    (2 * (Real.cos a : ℂ)) * (2 * (Real.cos b : ℂ)) by ring, cos_wave, cos_wave]
  field_simp [wn]; ring

theorem inner_moment (k l : ℕ) (a : ℝ) :
    avg (fun b => (((u a + v a b)^k * u a^l : ℝ) : ℂ)) =
      ∑ r ∈ range (k+1), (k.choose r : ℂ)^2 *
        ((1 + wave a^2)^(2*l+k) / (wave a^2)^(l+r)) := by
  have he (b : ℝ) : (((u a + v a b)^k * u a^l : ℝ) : ℂ) =
      ((1 + wave a^2)^(2*l+k) / (wave a^2)^l) *
      ((1 + (wave a)⁻¹ * wave b)^k * (1 + (wave a)⁻¹ / wave b)^k) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, uv_eq, u_eq,
      div_pow, mul_pow, mul_pow, pow_add, pow_mul]
    ring
  simp_rw [he]
  rw [avg_mul, avg_pair, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inv_pow, pow_mul (wave a), pow_add (wave a ^ 2)]
  ring

def mean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..(2*Real.pi), f x) / (2*Real.pi)
theorem avg_real (f : ℝ → ℝ) : avg (fun x => (f x : ℂ)) = ↑(mean f) := by
  unfold avg mean
  rw [intervalIntegral.integral_ofReal]; push_cast; rfl

def coeff (k l : ℕ) : ℕ := ∑ r ∈ range (k+1), k.choose r ^ 2 * (2*l+k).choose (l+r)

theorem CT (k l : ℕ) :
    mean (fun a => mean (fun b => (u a + v a b)^k * u a^l)) = (coeff k l : ℝ) := by
  apply Complex.ofReal_injective
  rw [← avg_real]
  have hi (a : ℝ) := inner_moment k l a
  simp_rw [avg_real] at hi
  simp_rw [hi]
  rw [avg_sum _ (fun r a => (k.choose r : ℂ)^2 *
      ((1 + wave a^2)^(2*l+k) / (wave a^2)^(l+r)))
    (by intro r; unfold wave; fun_prop (disch := intro x; exact pow_ne_zero _ (pow_ne_zero _ (wn _))))]
  simp_rw [avg_mul, avg_binom]
  unfold coeff
  push_cast
  rfl

def arc : Measure ℝ := volume.restrict (Set.Ioc 0 (2*Real.pi))
instance arc_finite : IsFiniteMeasure arc := by unfold arc; infer_instance
def tor : Measure (ℝ × ℝ) := arc.prod arc
instance tor_finite : IsFiniteMeasure tor := by unfold tor; infer_instance
def moment (k l : ℕ) (p : ℝ × ℝ) := (u p.1 + v p.1 p.2)^k * u p.1^l
def area := (2 * Real.pi)^2

theorem u_range (a : ℝ) : 0 ≤ u a ∧ u a ≤ 4 := by
  unfold u
  constructor
  · positivity
  · nlinarith [Real.cos_le_one a, Real.neg_one_le_cos a]

theorem moment_le (k l : ℕ) (p : ℝ × ℝ) : ‖moment k l p‖ ≤ 8^k * 4^l := by
  have hv : |v p.1 p.2| ≤ 4 := by
    unfold v
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.1)
      (show (0:ℝ) ≤ 4 by norm_num)) (Real.abs_cos_le_one p.2) (abs_nonneg _) (by norm_num)
  have hu : |u p.1| ≤ 4 := by rw [abs_of_nonneg (u_range _).1]; exact (u_range _).2
  have huv : |u p.1 + v p.1 p.2| ≤ 8 := (abs_add_le _ _).trans (by linarith)
  unfold moment
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  gcongr

theorem int_moment (k l : ℕ) : Integrable (moment k l) tor :=
  (integrable_const ((8:ℝ)^k * 4^l)).mono'
    (show Continuous (moment k l) by unfold moment u v; fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall (moment_le k l))

theorem tor_CT (k l : ℕ) : (∫ p, moment k l p ∂tor) = area * coeff k l := by
  have h := CT k l
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold mean at h
  simp_rw [intervalIntegral.integral_of_le hpi.le, integral_div] at h
  rw [tor, integral_prod _ (int_moment k l)]
  unfold arc moment area
  field_simp at h
  linarith


end
end SunAverage


-- Input
-- Source blob 1aaf402a31d1026038f86ddaf10cea77e2cfac0c
-- Source (adapted, Apache-2.0): https://github.com/lefttosolve2/open-math-agents/blob/ed2092e6f39298af1cbd8e6102108504c6e3e8d1/proofs/mo-492147.R1.H1.lean#L2-L989

-- Series expansion from the proof of mo-492147.R1.H1


namespace Mo492147R1H1Proof

open Finset Filter OMA.S_mo_492147
open scoped Topology

/-! ### Part 1: Three-Vandermonde Binomial Identity -/

private lemma vandermonde_range (m n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), m.choose i * n.choose (k - i) = (m + n).choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j) k]

private lemma vandermonde_range_rev (m n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), m.choose (k - j) * n.choose j = (m + n).choose k := by
  have h := vandermonde_range n m k
  rw [add_comm n m] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma choose_three_vandermonde {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k =
    n.choose p * (n + p).choose p * n.choose q * (n + q).choose q := by
  let S := (Finset.range (n + 1)).filter (fun k => p ≤ k ∧ q ≤ k ∧ k ≤ p + q)
  have hS :
      ∑ k ∈ Finset.range (n + 1),
        (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k =
      n.choose p * (p + q).choose q *
        ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_of_ne (p := fun k => p ≤ k ∧ q ≤ k ∧ k ≤ p + q)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨_, hpk, hqk, _⟩
      have h1 : (n + k).choose k = (n + k).choose n := Nat.choose_symm_add.symm
      have h2 : n.choose k * k.choose p = n.choose p * (n - p).choose (k - p) :=
        Nat.choose_mul hpk
      have h3 : (p + q).choose k * k.choose q = (p + q).choose q * p.choose (k - q) := by
        have := Nat.choose_mul (n := p + q) (k := k) (s := q) hqk
        simpa [Nat.add_sub_cancel] using this
      calc
        (n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k
            = (n + k).choose k * (n.choose k * k.choose p) * ((p + q).choose k * k.choose q) := by
              ring
        _ = (n + k).choose n * (n.choose p * (n - p).choose (k - p)) *
              ((p + q).choose q * p.choose (k - q)) := by
              rw [h1, h2, h3]
        _ = n.choose p * (p + q).choose q *
              ((n + k).choose n * (n - p).choose (k - p) * p.choose (k - q)) := by
              ring
    · intro k _ hne
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
      · by_contra hlt
        exact hne (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)])
  rw [hS]
  have hstep2 :
      ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) =
      ∑ j ∈ Finset.range (n - p + 1),
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) := by
    have hexpand :
        ∑ k ∈ S, (n + k).choose n * (n - p).choose (k - p) * p.choose (k - q) =
        ∑ k ∈ S, ∑ j ∈ Finset.range (n - p + 1),
          (n + p).choose (n - j) * (n - p).choose j *
            ((n - p - j).choose (n - k) * p.choose (k - q)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkn, hpk, hqk, hkpq⟩
      have hnk : n + k = (n + p) + (k - p) := by omega
      have hv : (n + k).choose n =
          ∑ j ∈ Finset.range (n - p + 1), (n + p).choose (n - j) * (k - p).choose j := by
        rw [hnk, ← vandermonde_range_rev (n + p) (k - p) n]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        simp only [Finset.mem_range] at hj
        have : k - p < j := by omega
        simp [Nat.choose_eq_zero_of_lt this]
      rw [hv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hmul : (n - p).choose (k - p) * (k - p).choose j =
          (n - p).choose j * (n - p - j).choose (n - k) := by
        by_cases hjk : j ≤ k - p
        · rw [Nat.choose_mul hjk]
          congr 1
          have hsub : k - p - j ≤ n - p - j := by omega
          rw [← Nat.choose_symm hsub]
          congr 1
          omega
        · have hjk' : k - p < j := Nat.lt_of_not_ge hjk
          rw [Nat.choose_eq_zero_of_lt hjk', mul_zero]
          have hgt : n - p - j < n - k := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
      calc
        (n + p).choose (n - j) * (k - p).choose j * (n - p).choose (k - p) * p.choose (k - q)
            = (n + p).choose (n - j) * ((n - p).choose (k - p) * (k - p).choose j) * p.choose (k - q) := by
              ring
        _ = (n + p).choose (n - j) * ((n - p).choose j * (n - p - j).choose (n - k)) * p.choose (k - q) := by
              rw [hmul]
        _ = (n + p).choose (n - j) * (n - p).choose j * ((n - p - j).choose (n - k) * p.choose (k - q)) := by
              ring
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [← Finset.mul_sum]
    congr 1
    let R := (Finset.range (n - q + 1)).filter (fun r => p ≤ n - r ∧ n - r ≤ p + q)
    have hR_eq :
        ∑ r ∈ Finset.range (n - q + 1), (n - p - j).choose r * p.choose (n - q - r) =
        ∑ r ∈ R, (n - p - j).choose r * p.choose (n - q - r) := by
      rw [← Finset.sum_filter_of_ne (p := fun r => p ≤ n - r ∧ n - r ≤ p + q)]
      intro r hr hne
      simp only [Finset.mem_range] at hr
      constructor
      · by_contra hlt
        have hgt : n - p - j < r := by omega
        exact hne (by simp [Nat.choose_eq_zero_of_lt hgt])
      · by_contra hlt
        have hgt : p < n - q - r := by omega
        exact hne (by simp [Nat.choose_eq_zero_of_lt hgt])
    have hbij :
        ∑ k ∈ S, (n - p - j).choose (n - k) * p.choose (k - q) =
        ∑ r ∈ R, (n - p - j).choose r * p.choose (n - q - r) := by
      refine Finset.sum_nbij' (fun k => n - k) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S, R, Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · intro r hr
        simp only [S, R, Finset.mem_filter, Finset.mem_range] at hr ⊢
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        omega
      · intro r hr
        simp only [R, Finset.mem_filter, Finset.mem_range] at hr
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        have : n - q - (n - k) = k - q := by omega
        rw [this]
    rw [hbij, ← hR_eq, vandermonde_range]
    have : n - p - j + p = n - j := by omega
    rw [this]
  rw [hstep2]
  have hstep3 :
      ∑ j ∈ Finset.range (n - p + 1),
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
      (n + p).choose (n - q) * (n + q).choose q := by
    let M := min (n - p) q
    have htrim1 :
        ∑ j ∈ Finset.range (n - p + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
        ∑ j ∈ Finset.range (M + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      have hlt : n - j < n - q := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have htrim2 :
        ∑ j ∈ Finset.range (q + 1), (n - p).choose j * (p + q).choose (q - j) =
        ∑ j ∈ Finset.range (M + 1), (n - p).choose j * (p + q).choose (q - j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      have hlt : n - p < j := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have hmain :
        ∑ j ∈ Finset.range (M + 1),
          (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q) =
        (n + p).choose (n - q) *
          ∑ j ∈ Finset.range (M + 1), (n - p).choose j * (p + q).choose (q - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hmul : (n + p).choose (n - j) * (n - j).choose (n - q) =
          (n + p).choose (n - q) * (p + q).choose (q - j) := by
        have hle : n - q ≤ n - j := by omega
        have := Nat.choose_mul (n := n + p) (k := n - j) (s := n - q) hle
        have hsub1 : n + p - (n - q) = p + q := by omega
        have hsub2 : n - j - (n - q) = q - j := by omega
        rw [hsub1, hsub2] at this
        exact this
      calc
        (n + p).choose (n - j) * (n - p).choose j * (n - j).choose (n - q)
            = ((n + p).choose (n - j) * (n - j).choose (n - q)) * (n - p).choose j := by ring
        _ = ((n + p).choose (n - q) * (p + q).choose (q - j)) * (n - p).choose j := by rw [hmul]
        _ = (n + p).choose (n - q) * ((n - p).choose j * (p + q).choose (q - j)) := by ring
    rw [htrim1, hmain, ← htrim2, vandermonde_range]
    have : n - p + (p + q) = n + q := by omega
    rw [this]
  rw [hstep3]
  have hfinal : (p + q).choose q * (n + p).choose (n - q) = (n + p).choose p * n.choose q := by
    have h1 : (n + p).choose (n - q) = (n + p).choose (p + q) := by
      have hle : n - q ≤ n + p := by omega
      rw [← Nat.choose_symm hle]
      congr 1; omega
    have h2 : (p + q).choose q = (p + q).choose p := Nat.choose_symm_add.symm
    rw [h1, h2, mul_comm]
    have h3 := Nat.choose_mul (n := n + p) (k := p + q) (s := p) (by omega)
    have hs1 : n + p - p = n := by omega
    have hs2 : p + q - p = q := by omega
    rw [hs1, hs2] at h3
    exact h3
  calc
    n.choose p * (p + q).choose q * ((n + p).choose (n - q) * (n + q).choose q)
        = n.choose p * ((p + q).choose q * (n + p).choose (n - q)) * (n + q).choose q := by ring
    _ = n.choose p * ((n + p).choose p * n.choose q) * (n + q).choose q := by rw [hfinal]
    _ = n.choose p * (n + p).choose p * n.choose q * (n + q).choose q := by ring

/-! ### Part 2: Homogenized Legendre Product Identity in any CommRing -/

private lemma legendre_single_homog {R : Type*} [CommRing R] (n : ℕ) (a u : R) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i) =
    ∑ p ∈ Finset.range (n + 1), ((n.choose p * (n + p).choose p : ℕ) : R) * a ^ p * u ^ (n - p) := by
  have hexp :
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i) =
      ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1),
        if i ≤ p then
          ((n.choose i ^ 2 * (n - i).choose (p - i) : ℕ) : R) * a ^ p * u ^ (n - p)
        else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [add_comm u a, add_pow, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r => i + r) (fun p => p - i) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    · intro r _
      omega
    · intro p hp
      simp only [Finset.mem_filter] at hp
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub1 : i + r - i = r := by omega
      have hsub2 : n - (i + r) = n - i - r := by omega
      rw [hsub1, hsub2]
      push_cast
      rw [pow_add]
      ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (n + 1)).filter (fun i => i ≤ p) = Finset.range (p + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  simp only [← Finset.sum_mul]
  congr 2
  have hsum :
      ∑ i ∈ Finset.range (p + 1), n.choose i ^ 2 * (n - i).choose (p - i) =
      n.choose p * (n + p).choose p := by
    have hstep :
        ∑ i ∈ Finset.range (p + 1), n.choose i ^ 2 * (n - i).choose (p - i) =
        n.choose p * ∑ i ∈ Finset.range (p + 1), n.choose i * p.choose (p - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have h1 : n.choose p * p.choose i = n.choose i * (n - i).choose (p - i) :=
        Nat.choose_mul (by omega)
      have h2 : p.choose (p - i) = p.choose i := Nat.choose_symm (by omega)
      rw [h2]
      calc
        n.choose i ^ 2 * (n - i).choose (p - i)
            = n.choose i * (n.choose i * (n - i).choose (p - i)) := by ring
        _ = n.choose i * (n.choose p * p.choose i) := by rw [← h1]
        _ = n.choose p * (n.choose i * p.choose i) := by ring
    rw [hstep, vandermonde_range]
  have hcast :
      (∑ i ∈ Finset.range (p + 1), ((n.choose i ^ 2 * (n - i).choose (p - i) : ℕ) : R)) =
      ((n.choose p * (n + p).choose p : ℕ) : R) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → R) hsum
  exact hcast

private lemma legendre_rhs_inner {R : Type*} [CommRing R] (k : ℕ) (a u b v : R) :
    ∑ r ∈ Finset.range (k + 1),
      (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
    ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
      ((k.choose p * k.choose q * (p + q).choose k : ℕ) : R) *
        a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
  have hexp :
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
      ∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
        if r ≤ p ∧ k - r ≤ q then
          ((k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) : ℕ) : R) *
            a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q)
        else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h1 : (u + a) ^ (k - r) =
        ∑ p ∈ Finset.range (k + 1),
          if r ≤ p then ((k - r).choose (p - r) : R) * a ^ (p - r) * u ^ (k - p) else 0 := by
      rw [add_comm u a, add_pow, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun d => r + d) (fun p => p - r) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
      · intro d _; omega
      · intro p hp; simp only [Finset.mem_filter] at hp; omega
      · intro d hd
        simp only [Finset.mem_range] at hd
        have hs1 : r + d - r = d := by omega
        have hs2 : k - (r + d) = k - r - d := by omega
        rw [hs1, hs2]; ring
    have h2 : (v + b) ^ r =
        ∑ q ∈ Finset.range (k + 1),
          if k - r ≤ q then (r.choose (q - (k - r)) : R) * b ^ (q - (k - r)) * v ^ (k - q) else 0 := by
      rw [add_comm v b, add_pow, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun d => k - r + d) (fun q => q - (k - r)) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
      · intro d _; omega
      · intro q hq; simp only [Finset.mem_filter] at hq; omega
      · intro d hd
        simp only [Finset.mem_range] at hd
        have hs1 : k - r + d - (k - r) = d := by omega
        have hs2 : k - (k - r + d) = r - d := by omega
        rw [hs1, hs2]; ring
    have hrearr :
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
        ((k.choose r : R) ^ 2 * a ^ r * b ^ (k - r)) * ((u + a) ^ (k - r) * (v + b) ^ r) := by ring
    rw [hrearr, h1, h2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_range] at hp hq
    by_cases hrp : r ≤ p
    · by_cases hkrq : k - r ≤ q
      · rw [if_pos hrp, if_pos hkrq, if_pos (And.intro hrp hkrq)]
        have hp_eq : r + (p - r) = p := by omega
        have hq_eq : (k - r) + (q - (k - r)) = q := by omega
        push_cast
        calc
          (k.choose r : R) ^ 2 * a ^ r * b ^ (k - r) *
              (((k - r).choose (p - r) : R) * a ^ (p - r) * u ^ (k - p) *
                ((r.choose (q - (k - r)) : R) * b ^ (q - (k - r)) * v ^ (k - q)))
              = (k.choose r : R) ^ 2 * ((k - r).choose (p - r) : R) * (r.choose (q - (k - r)) : R) *
                  (a ^ r * a ^ (p - r)) * u ^ (k - p) * (b ^ (k - r) * b ^ (q - (k - r))) * v ^ (k - q) := by
                ring
          _ = (k.choose r : R) ^ 2 * ((k - r).choose (p - r) : R) * (r.choose (q - (k - r)) : R) *
                  a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
                rw [← pow_add, ← pow_add, hp_eq, hq_eq]
      · rw [if_pos hrp, if_neg hkrq, if_neg (fun h => hkrq h.2)]
        ring
    · simp [hrp]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_range] at hp hq
  have hterm :
      ∑ r ∈ Finset.range (k + 1),
        (if r ≤ p ∧ k - r ≤ q then
          ((k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) : ℕ) : R) *
            a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q)
        else 0) =
      ((∑ r ∈ Finset.range (k + 1), k.choose p * k.choose q * (p.choose r * q.choose (k - r)) : ℕ) : R) *
        a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q) := by
    rw [Nat.cast_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    by_cases hcond : r ≤ p ∧ k - r ≤ q
    · rw [if_pos hcond]
      rcases hcond with ⟨hrp, hkrq⟩
      have h1 : k.choose r * (k - r).choose (p - r) = k.choose p * p.choose r :=
        (Nat.choose_mul hrp).symm
      have h2 : k.choose r * r.choose (q - (k - r)) = k.choose q * q.choose (k - r) := by
        have h := (Nat.choose_mul (n := k) (k := q) (s := k - r) hkrq).symm
        rwa [Nat.choose_symm (by omega : r ≤ k), Nat.sub_sub_self (by omega : r ≤ k)] at h
      have hnat : k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r)) =
          k.choose p * k.choose q * (p.choose r * q.choose (k - r)) := by
        calc
          k.choose r ^ 2 * (k - r).choose (p - r) * r.choose (q - (k - r))
              = (k.choose r * (k - r).choose (p - r)) * (k.choose r * r.choose (q - (k - r))) := by ring
          _ = (k.choose p * p.choose r) * (k.choose q * q.choose (k - r)) := by rw [h1, h2]
          _ = k.choose p * k.choose q * (p.choose r * q.choose (k - r)) := by ring
      rw [hnat]
    · rw [if_neg hcond]
      have hzero : p.choose r * q.choose (k - r) = 0 := by
        by_cases hrp : r ≤ p
        · have hlt : q < k - r := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
        · have hlt : p < r := by omega
          simp [Nat.choose_eq_zero_of_lt hlt]
      have h0 : k.choose p * k.choose q * (p.choose r * q.choose (k - r)) = 0 := by
        rw [hzero, mul_zero]
      rw [h0, Nat.cast_zero]
      ring
  rw [hterm]
  congr 4
  have hsum :
      ∑ r ∈ Finset.range (k + 1), k.choose p * k.choose q * (p.choose r * q.choose (k - r)) =
      k.choose p * k.choose q * (p + q).choose k := by
    rw [← Finset.mul_sum, vandermonde_range]
  exact congrArg (Nat.cast : ℕ → R) hsum

private lemma legendre_homog {R : Type*} [CommRing R] (n : ℕ) (a u b v : R) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : R) ^ 2 * a ^ i * (u + a) ^ (n - i)) *
    (∑ j ∈ Finset.range (n + 1), (n.choose j : R) ^ 2 * b ^ j * (v + b) ^ (n - j)) =
    ∑ k ∈ Finset.range (n + 1), ((n + k).choose k * n.choose k : R) * (u * v) ^ (n - k) *
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r := by
  rw [legendre_single_homog n a u, legendre_single_homog n b v]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1), ((n + k).choose k * n.choose k : R) * (u * v) ^ (n - k) *
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : R) ^ 2 * a ^ r * (u + a) ^ (k - r) * b ^ (k - r) * (v + b) ^ r =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (((n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k : ℕ) : R) *
          (a ^ p * u ^ (n - p) * b ^ q * v ^ (n - q)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [legendre_rhs_inner k a u b v, Finset.mul_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_range] at hp
      have hlt : k < p := by omega
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro p hp
      simp only [Finset.mem_range] at hp
      rw [Finset.mul_sum]
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_range] at hq
        have hlt : k < q := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro q hq
        simp only [Finset.mem_range] at hq
        have hpu : (n - k) + (k - p) = n - p := by omega
        have hqv : (n - k) + (k - q) = n - q := by omega
        rw [mul_pow]
        push_cast
        calc
          ((n + k).choose k : R) * (n.choose k : R) * (u ^ (n - k) * v ^ (n - k)) *
              ((k.choose p : R) * (k.choose q : R) * ((p + q).choose k : R) *
                a ^ p * u ^ (k - p) * b ^ q * v ^ (k - q))
              = ((n + k).choose k : R) * (n.choose k : R) * (k.choose p : R) * (k.choose q : R) *
                  ((p + q).choose k : R) *
                  (a ^ p * (u ^ (n - k) * u ^ (k - p)) * b ^ q * (v ^ (n - k) * v ^ (k - q))) := by
                ring
          _ = ((n + k).choose k : R) * (n.choose k : R) * (k.choose p : R) * (k.choose q : R) *
                  ((p + q).choose k : R) *
                  (a ^ p * u ^ (n - p) * b ^ q * v ^ (n - q)) := by
                rw [← pow_add, ← pow_add, hpu, hqv]
  rw [hrhs, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_range] at hp hq
  rw [← Finset.sum_mul]
  have hcast :
      (∑ k ∈ Finset.range (n + 1),
        (((n + k).choose k * n.choose k * k.choose p * k.choose q * (p + q).choose k : ℕ) : R)) =
      ((n.choose p * (n + p).choose p * n.choose q * (n + q).choose q : ℕ) : R) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → R)
      (choose_three_vandermonde (n := n) (p := p) (q := q) (by omega) (by omega))
  rw [hcast]
  push_cast
  ring

/-! ### Part 3: Polynomial Extraction of a_n(x) -/

private def dCoeff (k s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r)

private noncomputable def cCoeff (k s : ℕ) : ℝ :=
  (-1 : ℝ) ^ s * (((2 * k).choose k * (2 * k + s).choose s * dCoeff k s : ℕ) : ℝ)

private lemma coeff_one_add_X_pow_mul_X_pow (m d n : ℕ) (hd : d ≤ n) :
    ((1 + Polynomial.X : Polynomial ℝ) ^ m * Polynomial.X ^ d).coeff n =
      (m.choose (n - d) : ℝ) := by
  have hn : n = (n - d) + d := by omega
  conv_lhs => rw [hn]
  rw [Polynomial.coeff_mul_X_pow, add_comm (1 : Polynomial ℝ) Polynomial.X, add_pow]
  rw [Polynomial.finsetSum_coeff]
  have hsum :
      ∑ i ∈ Finset.range (m + 1),
        (Polynomial.X ^ i * (1 : Polynomial ℝ) ^ (m - i) * (m.choose i : Polynomial ℝ)).coeff (n - d) =
      ∑ i ∈ Finset.range (m + 1), if i = n - d then (m.choose i : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one]
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = n - d <;> simp [h, eq_comm]
  rw [hsum]
  by_cases hle : n - d ≤ m
  · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) (n - d)]
    simp [Finset.mem_range, Nat.lt_succ_iff.mpr hle]
  · rw [Finset.sum_eq_zero]
    · exact (Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))).symm
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [if_neg (by omega)]

private lemma choose_nk_mul (n k s : ℕ) (hks : k + s ≤ n) :
    (n + k).choose k * n.choose k * (n - k).choose s =
    (2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) := by
  have h1 : (n + k).choose (2 * k) * (2 * k).choose k = (n + k).choose k * n.choose k := by
    have := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
    have hs1 : n + k - k = n := by omega
    have hs2 : 2 * k - k = k := by omega
    rw [hs1, hs2] at this
    exact this
  have h2 : (n + k).choose (2 * k + s) * (2 * k + s).choose (2 * k) =
      (n + k).choose (2 * k) * (n - k).choose s := by
    have := Nat.choose_mul (n := n + k) (k := 2 * k + s) (s := 2 * k) (by omega)
    have hs1 : n + k - 2 * k = n - k := by omega
    have hs2 : 2 * k + s - 2 * k = s := by omega
    rw [hs1, hs2] at this
    exact this
  have h3 : (2 * k + s).choose (2 * k) = (2 * k + s).choose s := by
    rw [← Nat.choose_symm (by omega : 2 * k ≤ 2 * k + s)]
    congr 1; omega
  rw [← h1]
  calc
    (n + k).choose (2 * k) * (2 * k).choose k * (n - k).choose s
        = (2 * k).choose k * ((n + k).choose (2 * k) * (n - k).choose s) := by ring
    _ = (2 * k).choose k * ((n + k).choose (2 * k + s) * (2 * k + s).choose (2 * k)) := by rw [← h2]
    _ = (2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) := by rw [h3]; ring

private lemma a_eq_sum_ks (n : ℕ) (x : ℝ) :
    a n x =
    ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - k + 1),
      cCoeff k s * ((n + k).choose (2 * k + s) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
  let P1 : Polynomial ℝ := Polynomial.C x * (1 + Polynomial.X)
  let U1 : Polynomial ℝ := 1 - P1
  let V1 : Polynomial ℝ := Polynomial.X - P1
  have hUA : U1 + P1 = 1 := by simp [U1]
  have hVB : V1 + P1 = Polynomial.X := by simp [V1]
  have hUV : U1 * V1 = Polynomial.X + Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2 := by
    simp only [U1, V1, P1, map_neg, map_mul, map_sub, map_one]
    ring
  have hid := congrArg (fun p : Polynomial ℝ => p.coeff n) (legendre_homog n P1 U1 P1 V1)
  rw [hUA, hVB] at hid
  have hlhs :
      ((∑ i ∈ Finset.range (n + 1), ((n.choose i : Polynomial ℝ)) ^ 2 * P1 ^ i * 1 ^ (n - i)) *
       (∑ j ∈ Finset.range (n + 1), ((n.choose j : Polynomial ℝ)) ^ 2 * P1 ^ j * Polynomial.X ^ (n - j))).coeff n =
      a n x := by
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    unfold a
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    simp only [one_pow, mul_one, P1, mul_pow]
    have hpoly :
        (n.choose i : Polynomial ℝ) ^ 2 * (Polynomial.C x ^ i * (1 + Polynomial.X) ^ i) *
          ((n.choose j : Polynomial ℝ) ^ 2 * (Polynomial.C x ^ j * (1 + Polynomial.X) ^ j) *
            Polynomial.X ^ (n - j)) =
        Polynomial.C (((n.choose i) ^ 2 * (n.choose j) ^ 2 : ℕ) * x ^ (i + j)) *
          ((1 + Polynomial.X) ^ (i + j) * Polynomial.X ^ (n - j)) := by
      simp only [map_mul, map_pow, map_natCast]
      push_cast
      rw [pow_add, pow_add]
      ring
    rw [hpoly, Polynomial.coeff_C_mul, coeff_one_add_X_pow_mul_X_pow (i + j) (n - j) n (by omega)]
    have hsub : n - (n - j) = j := by omega
    have hsym : (i + j).choose j = (i + j).choose i := Nat.choose_symm_add.symm
    rw [hsub, hsym]
    push_cast
    ring
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
        (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) * (U1 * V1) ^ (n - k) *
        ∑ r ∈ Finset.range (k + 1),
          ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r).coeff n =
      ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - k + 1),
        cCoeff k s * ((n + k).choose (2 * k + s) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hpow : (U1 * V1) ^ (n - k) =
        ∑ s ∈ Finset.range (n - k + 1),
          (Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
            Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ) := by
      rw [hUV, add_comm Polynomial.X _, add_pow]
    have hdist :
        (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) * (U1 * V1) ^ (n - k) *
          ∑ r ∈ Finset.range (k + 1),
            ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r =
        ∑ s ∈ Finset.range (n - k + 1),
          (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
          ∑ r ∈ Finset.range (k + 1),
            ((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r := by
      rw [hpow]
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
    rw [hdist, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range] at hs
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hinner :
        ∑ r ∈ Finset.range (k + 1),
          ((((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
            (((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r)).coeff n =
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ s * (((n + k).choose k * n.choose k * (n - k).choose s : ℕ) : ℝ) *
            ((k.choose r ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ) * x ^ (k + s) * (1 - x) ^ s := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_range] at hr
      have hpoly :
          (((n + k).choose k : Polynomial ℝ) * (n.choose k : Polynomial ℝ)) *
            ((Polynomial.C (-(x * (1 - x))) * (1 + Polynomial.X) ^ 2) ^ s *
              Polynomial.X ^ (n - k - s) * ((n - k).choose s : Polynomial ℝ)) *
            (((k.choose r : Polynomial ℝ)) ^ 2 * P1 ^ r * 1 ^ (k - r) * P1 ^ (k - r) * Polynomial.X ^ r) =
          Polynomial.C ((-1 : ℝ) ^ s * (((n + k).choose k * n.choose k * (n - k).choose s * k.choose r ^ 2 : ℕ) : ℝ) *
              x ^ (k + s) * (1 - x) ^ s) *
            ((1 + Polynomial.X) ^ (2 * s + k) * Polynomial.X ^ (n - k - s + r)) := by
        have hkr : r + (k - r) = k := by omega
        simp only [one_pow, mul_one, P1, mul_pow, map_mul, map_pow, map_neg, map_natCast, map_one]
        push_cast
        rw [show (1 + Polynomial.X) ^ (2 * s + k) = ((1 + Polynomial.X) ^ 2) ^ s * ((1 + Polynomial.X) ^ r * (1 + Polynomial.X) ^ (k - r)) by
          rw [← pow_mul, ← pow_add, ← pow_add, hkr]]
        rw [show Polynomial.X ^ (n - k - s + r) = Polynomial.X ^ (n - k - s) * Polynomial.X ^ r by
          rw [pow_add]]
        rw [show Polynomial.C x ^ (k + s) = Polynomial.C x ^ s * (Polynomial.C x ^ r * Polynomial.C x ^ (k - r)) by
          rw [← pow_add, ← pow_add, hkr, add_comm]]
        rw [show (-(Polynomial.C x * Polynomial.C (1 - x))) ^ s =
            (-1 : Polynomial ℝ) ^ s * (Polynomial.C x ^ s * Polynomial.C (1 - x) ^ s) by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]]
        ring
      rw [hpoly, Polynomial.coeff_C_mul,
        coeff_one_add_X_pow_mul_X_pow (2 * s + k) (n - k - s + r) n (by omega)]
      have hsym : (2 * s + k).choose (n - (n - k - s + r)) = (2 * s + k).choose (s + r) := by
        have hsub : n - (n - k - s + r) = k + s - r := by omega
        rw [hsub, ← Nat.choose_symm (by omega : k + s - r ≤ 2 * s + k)]
        congr 1; omega
      rw [hsym]
      push_cast
      ring
    rw [hinner]
    unfold cCoeff dCoeff
    have hcm := choose_nk_mul n k s (by omega)
    have hcmR : (((n + k).choose k * n.choose k * (n - k).choose s : ℕ) : ℝ) =
        (((2 * k).choose k * (2 * k + s).choose s * (n + k).choose (2 * k + s) : ℕ) : ℝ) := by
      exact_mod_cast hcm
    simp only [hcmR]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [← hlhs, hid, hrhs]

/-! ### Part 4: Negative Binomial Series -/

private lemma hockey_stick (m r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (i + m).choose m = (r + m + 1).choose (m + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : r + 1 + m = r + m + 1 := by omega
    rw [h1, add_comm]
    exact (Nat.choose_succ_succ (r + m + 1) m).symm

private lemma hasSum_choose_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    HasSum (fun r : ℕ => ((r + m).choose m : ℝ) * t ^ r) (1 / (1 - t) ^ (m + 1)) := by
  induction m with
  | zero =>
    simpa [one_div] using hasSum_geometric_of_lt_one ht0 ht1
  | succ m ih =>
    have hgeo : HasSum (fun j : ℕ => t ^ j) (1 / (1 - t)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one ht0 ht1
    have hnorm1 : Summable (fun i : ℕ => ‖((i + m).choose m : ℝ) * t ^ i‖) := by
      have : (fun i : ℕ => ‖((i + m).choose m : ℝ) * t ^ i‖) =
          (fun i : ℕ => ((i + m).choose m : ℝ) * t ^ i) := by
        ext i; exact Real.norm_of_nonneg (by positivity)
      rw [this]
      exact ih.summable
    have hnorm2 : Summable (fun j : ℕ => ‖t ^ j‖) := by
      have : (fun j : ℕ => ‖t ^ j‖) = (fun j : ℕ => t ^ j) := by
        ext j; exact Real.norm_of_nonneg (by positivity)
      rw [this]
      exact hgeo.summable
    have hprod_sum :
        Summable (fun p : ℕ × ℕ => ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2) :=
      Summable.mul_of_nonneg ih.summable hgeo.summable
        (fun _ => by positivity) (fun _ => by positivity)
    have hprod_hasSum :
        HasSum (fun p : ℕ × ℕ => ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2)
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) := by
      have heq : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) =
          ∑' p : ℕ × ℕ, ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2 := by
        rw [← ih.tsum_eq, ← hgeo.tsum_eq, tsum_mul_tsum_of_summable_norm hnorm1 hnorm2]
      rw [heq]
      exact hprod_sum.hasSum
    let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
      { toFun := fun s => (s.2.val, s.1 - s.2.val)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨r, i⟩ => by
          have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
          have hr : i.val + (r - i.val) = r := by omega
          exact Sigma.ext hr ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
        right_inv := fun ⟨a, b⟩ => by simp }
    have hsigma_hasSum :
        HasSum (fun s : Σ r : ℕ, Fin (r + 1) =>
          ((s.2.val + m).choose m : ℝ) * t ^ s.2.val * t ^ (s.1 - s.2.val))
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) :=
      (e.hasSum_iff).mpr hprod_hasSum
    have hfiber : ∀ r : ℕ,
        HasSum (fun i : Fin (r + 1) => ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val))
          (((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r) := by
      intro r
      convert hasSum_fintype (fun i : Fin (r + 1) =>
        ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val)) using 1
      have hfin :
          ∑ i : Fin (r + 1), ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val) =
          (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) * t ^ r := by
        rw [Finset.sum_mul, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      rw [hfin]
      have hhs : (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) =
          ((r + (m + 1)).choose (m + 1) : ℝ) := by
        have h := hockey_stick m r
        have h1 : r + m + 1 = r + (m + 1) := by omega
        rw [h1] at h
        exact_mod_cast h
      rw [hhs]
    have hres := hsigma_hasSum.sigma hfiber
    have hval : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) = 1 / (1 - t) ^ (m + 1 + 1) := by
      have h1t : 1 - t ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [h1t]
      ring
    rwa [hval] at hres

/-! ### Part 5: Bounds and Double-Series Identity -/

private lemma abs_cCoeff_le (k s : ℕ) :
    |cCoeff k s| ≤ ((2 * k + s).choose s : ℝ) * (32 : ℝ) ^ k * (4 : ℝ) ^ s := by
  unfold cCoeff dCoeff
  have h1 : |(-1 : ℝ) ^ s| = 1 := by simp
  rw [abs_mul, h1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h2k : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
    have hle : (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
    have h4 : (2 ^ (2 * k) : ℕ) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h4] at hle
    exact_mod_cast hle
  have hd : (∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) ≤
      8 ^ k * 4 ^ s := by
    calc
      ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r)
          ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * 2 ^ (2 * s + k) := by
            refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = (∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2) * 2 ^ (2 * s + k) := by
            rw [← Finset.sum_mul]
      _ ≤ 4 ^ k * (4 ^ s * 2 ^ k) := by
            have hsq : ∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 = (2 * k).choose k := by
              have hv := vandermonde_range k k k
              have h2 : k + k = 2 * k := by omega
              rw [h2] at hv
              rw [← hv]
              refine Finset.sum_congr rfl fun r hr => ?_
              simp only [Finset.mem_range] at hr
              rw [Nat.choose_symm (by omega : r ≤ k), sq]
            have h4k : (2 * k).choose k ≤ 4 ^ k := by
              have := Nat.choose_le_two_pow (2 * k) k
              rwa [pow_mul] at this
            have h2sk : 2 ^ (2 * s + k) = 4 ^ s * 2 ^ k := by
              rw [pow_add, pow_mul]; norm_num
            rw [hsq, h2sk]
            exact Nat.mul_le_mul_right _ h4k
      _ = 8 ^ k * 4 ^ s := by
            have : 4 ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
            calc 4 ^ k * (4 ^ s * 2 ^ k) = (4 ^ k * 2 ^ k) * 4 ^ s := by ring
            _ = 8 ^ k * 4 ^ s := by rw [this]
  have hdR : ((∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ) ≤
      (8 : ℝ) ^ k * (4 : ℝ) ^ s := by
    exact_mod_cast hd
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    ((2 * k).choose k : ℝ) * ((2 * k + s).choose s : ℝ) *
        ((∑ r ∈ Finset.range (k + 1), (k.choose r) ^ 2 * (2 * s + k).choose (s + r) : ℕ) : ℝ)
        ≤ (4 : ℝ) ^ k * ((2 * k + s).choose s : ℝ) * ((8 : ℝ) ^ k * (4 : ℝ) ^ s) := by
          gcongr
    _ = ((2 * k + s).choose s : ℝ) * ((4 : ℝ) * 8) ^ k * (4 : ℝ) ^ s := by
          rw [mul_pow]; ring
    _ = ((2 * k + s).choose s : ℝ) * (32 : ℝ) ^ k * (4 : ℝ) ^ s := by norm_num

private lemma summable_choose_weighted {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hv1 : v < 1) (huv : u / (1 - v) ^ 2 < 1) :
    Summable (fun p : ℕ × ℕ => ((2 * p.1 + p.2).choose p.2 : ℝ) * u ^ p.1 * v ^ p.2) := by
  have h1v : 1 - v ≠ 0 := by linarith
  have hinner : ∀ k : ℕ,
      HasSum (fun s : ℕ => ((2 * k + s).choose s : ℝ) * u ^ k * v ^ s)
        (u ^ k / (1 - v) ^ (2 * k + 1)) := by
    intro k
    have hs := hasSum_choose_mul_pow hv0 hv1 (2 * k)
    have heq : (fun s : ℕ => ((2 * k + s).choose s : ℝ) * u ^ k * v ^ s) =
        (fun s : ℕ => u ^ k * (((s + 2 * k).choose (2 * k) : ℝ) * v ^ s)) := by
      ext s
      have hsym : (2 * k + s).choose s = (s + 2 * k).choose (2 * k) := by
        rw [add_comm (2 * k) s, ← Nat.choose_symm (by omega : 2 * k ≤ s + 2 * k)]
        congr 1; omega
      rw [hsym]; ring
    rw [heq]
    have hmul := hs.mul_left (u ^ k)
    rwa [mul_one_div] at hmul
  have houter : Summable (fun k : ℕ => u ^ k / (1 - v) ^ (2 * k + 1)) := by
    have hgeo : Summable (fun k : ℕ => (u / (1 - v) ^ 2) ^ k) :=
      summable_geometric_of_lt_one (by positivity) huv
    have h1 := hgeo.mul_left (1 / (1 - v))
    have heq : (fun k : ℕ => 1 / (1 - v) * (u / (1 - v) ^ 2) ^ k) =
        (fun k : ℕ => u ^ k / (1 - v) ^ (2 * k + 1)) := by
      ext k
      rw [div_pow, ← pow_mul, mul_comm 2 k, pow_succ]
      field_simp [h1v]
    rwa [← heq]
  refine (summable_prod_of_nonneg (fun p => by positivity)).mpr ?_
  refine ⟨fun k => (hinner k).summable, ?_⟩
  simpa [fun k => (hinner k).tsum_eq] using houter

private lemma summable_abs_cCoeff_mul {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hq1 : 4 * q < 1) (hpq : 32 * p / (1 - 4 * q) ^ 2 < 1) :
    Summable (fun z : ℕ × ℕ => |cCoeff z.1 z.2| * p ^ z.1 * q ^ z.2) := by
  have hdom := summable_choose_weighted (u := 32 * p) (v := 4 * q)
    (by positivity) (by positivity) hq1 hpq
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) hdom
  have hc := abs_cCoeff_le z.1 z.2
  calc
    |cCoeff z.1 z.2| * p ^ z.1 * q ^ z.2
        ≤ (((2 * z.1 + z.2).choose z.2 : ℝ) * (32 : ℝ) ^ z.1 * (4 : ℝ) ^ z.2) * p ^ z.1 * q ^ z.2 := by
          gcongr
    _ = ((2 * z.1 + z.2).choose z.2 : ℝ) * (32 * p) ^ z.1 * (4 * q) ^ z.2 := by
          rw [mul_pow, mul_pow]; ring

private noncomputable def Pfn (t x : ℝ) : ℝ := t * x / (1 - t) ^ 2
private noncomputable def Qfn (t x : ℝ) : ℝ := t * x * (1 - x) / (1 - t)

private lemma PQ_bounds {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 7) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 10) :
    0 ≤ Pfn t x ∧ Pfn t x ≤ 7 / 360 ∧ 0 ≤ Qfn t x ∧ Qfn t x ≤ 1 / 60 := by
  have h1t : (6 / 7 : ℝ) ≤ 1 - t := by linarith
  have h1t_pos : (0 : ℝ) < 1 - t := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  refine ⟨by unfold Pfn; positivity, ?_, by unfold Qfn; positivity, ?_⟩
  · unfold Pfn
    have hnum : t * x ≤ (1 / 7) * (1 / 10) := by nlinarith
    have hden : (6 / 7 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · unfold Qfn
    have htx : t * x ≤ (1 / 7) * (1 / 10) := by nlinarith
    have h1x1 : 1 - x ≤ 1 := by linarith
    have hnum : t * x * (1 - x) ≤ (1 / 7) * (1 / 10) := by nlinarith [mul_nonneg ht0 hx0]
    rw [div_le_iff₀ h1t_pos]
    nlinarith

private lemma one_sub_mul_G_eq_PQ_sum {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 7)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 10) :
    (1 - t) * (∑' n : ℕ, a n x * t ^ n) =
    ∑' p : ℕ × ℕ, cCoeff p.1 p.2 * Pfn t x ^ p.1 * Qfn t x ^ p.2 := by
  have h1t_pos : (0 : ℝ) < 1 - t := by linarith
  have ht1 : t < 1 := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  obtain ⟨hP0, hPmax, hQ0, hQmax⟩ := PQ_bounds ht0 ht hx0 hx
  have h4Q : 4 * Qfn t x < 1 := by linarith
  have h32P : 32 * Pfn t x / (1 - 4 * Qfn t x) ^ 2 < 1 := by
    have hd : (14 / 15 : ℝ) ≤ 1 - 4 * Qfn t x := by linarith
    have hd2 : (14 / 15 : ℝ) ^ 2 ≤ (1 - 4 * Qfn t x) ^ 2 := by nlinarith
    rw [div_lt_one (by positivity)]
    nlinarith
  have hPQ_abs : Summable (fun p : ℕ × ℕ => |cCoeff p.1 p.2| * Pfn t x ^ p.1 * Qfn t x ^ p.2) :=
    summable_abs_cCoeff_mul hP0 hQ0 h4Q h32P
  let f : ℕ → ℕ × ℕ → ℝ := fun n p =>
    if p.1 + p.2 ≤ n then
      cCoeff p.1 p.2 * ((n + p.1).choose (2 * p.1 + p.2) : ℝ) *
        x ^ (p.1 + p.2) * (1 - x) ^ p.2 * t ^ n
    else 0
  have hinner_abs : ∀ p : ℕ × ℕ,
      HasSum (fun n : ℕ => |f n p|)
        ((1 / (1 - t)) * (|cCoeff p.1 p.2| * Pfn t x ^ p.1 * Qfn t x ^ p.2)) := by
    intro ⟨k, s⟩
    have hzero : ∑ i ∈ Finset.range (k + s), |f i (k, s)| = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [f, show ¬ (k + s ≤ i) by omega]
    have htail : HasSum (fun r : ℕ => |f (r + (k + s)) (k, s)|)
        ((1 / (1 - t)) * (|cCoeff k s| * Pfn t x ^ k * Qfn t x ^ s)) := by
      have hnb := hasSum_choose_mul_pow ht0 ht1 (2 * k + s)
      have heq : (fun r : ℕ => |f (r + (k + s)) (k, s)|) =
          (fun r : ℕ => (|cCoeff k s| * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (((r + (2 * k + s)).choose (2 * k + s) : ℝ) * t ^ r)) := by
        ext r
        have hle : k + s ≤ r + (k + s) := by omega
        have hadd : r + (k + s) + k = r + (2 * k + s) := by omega
        simp only [f, if_pos hle, hadd]
        have hnc : |(((r + (2 * k + s)).choose (2 * k + s) : ℕ) : ℝ)| =
            (((r + (2 * k + s)).choose (2 * k + s) : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        have hnx : |x ^ (k + s)| = x ^ (k + s) := abs_of_nonneg (pow_nonneg hx0 _)
        have hn1x : |(1 - x) ^ s| = (1 - x) ^ s := abs_of_nonneg (pow_nonneg h1x _)
        have hnt : |t ^ (r + (k + s))| = t ^ (r + (k + s)) := abs_of_nonneg (pow_nonneg ht0 _)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hnc, hnx, hn1x, hnt, pow_add]
        ring
      rw [heq]
      have hval : (|cCoeff k s| * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (1 / (1 - t) ^ (2 * k + s + 1)) =
          (1 / (1 - t)) * (|cCoeff k s| * Pfn t x ^ k * Qfn t x ^ s) := by
        unfold Pfn Qfn
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add, pow_add,
          pow_succ]
        field_simp [h1t_pos.ne']
        ring
      rw [← hval]
      exact hnb.mul_left _
    exact (hasSum_nat_add_iff' (k + s) (f := fun n => |f n (k, s)|)).mp (by simpa [hzero] using htail)
  have hinner_val : ∀ p : ℕ × ℕ,
      HasSum (fun n : ℕ => f n p)
        ((1 / (1 - t)) * (cCoeff p.1 p.2 * Pfn t x ^ p.1 * Qfn t x ^ p.2)) := by
    intro ⟨k, s⟩
    have hzero : ∑ i ∈ Finset.range (k + s), f i (k, s) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [f, show ¬ (k + s ≤ i) by omega]
    have htail : HasSum (fun r : ℕ => f (r + (k + s)) (k, s))
        ((1 / (1 - t)) * (cCoeff k s * Pfn t x ^ k * Qfn t x ^ s)) := by
      have hnb := hasSum_choose_mul_pow ht0 ht1 (2 * k + s)
      have heq : (fun r : ℕ => f (r + (k + s)) (k, s)) =
          (fun r : ℕ => (cCoeff k s * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (((r + (2 * k + s)).choose (2 * k + s) : ℝ) * t ^ r)) := by
        ext r
        have hle : k + s ≤ r + (k + s) := by omega
        have hadd : r + (k + s) + k = r + (2 * k + s) := by omega
        simp only [f, if_pos hle, hadd, pow_add]
        ring
      rw [heq]
      have hval : (cCoeff k s * x ^ (k + s) * (1 - x) ^ s * t ^ (k + s)) *
            (1 / (1 - t) ^ (2 * k + s + 1)) =
          (1 / (1 - t)) * (cCoeff k s * Pfn t x ^ k * Qfn t x ^ s) := by
        unfold Pfn Qfn
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add, pow_add,
          pow_succ]
        field_simp [h1t_pos.ne']
        ring
      rw [← hval]
      exact hnb.mul_left _
    exact (hasSum_nat_add_iff' (k + s) (f := fun n => f n (k, s))).mp (by simpa [hzero] using htail)
  have hsum_abs_prod : Summable (fun z : (ℕ × ℕ) × ℕ => |f z.2 z.1|) := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ?_
    refine ⟨fun p => (hinner_abs p).summable, ?_⟩
    simpa [fun p => (hinner_abs p).tsum_eq] using hPQ_abs.mul_left (1 / (1 - t))
  have hsum_uncurry : Summable (Function.uncurry (fun (p : ℕ × ℕ) (n : ℕ) => f n p)) :=
    Summable.of_abs hsum_abs_prod
  have hsum_p : ∀ n : ℕ, ∑' p : ℕ × ℕ, f n p = a n x * t ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))]
    · rw [Finset.sum_product, a_eq_sum_ks n x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro s hs
        simp only [Finset.mem_sdiff, Finset.mem_range] at hs
        simp [f, show ¬ (k + s ≤ n) by omega]
      · intro s hs
        simp only [Finset.mem_range] at hs
        simp [f, show k + s ≤ n by omega]
    · intro ⟨k, s⟩ hnot
      simp only [Finset.mem_product, Finset.mem_range] at hnot
      simp [f, show ¬ (k + s ≤ n) by omega]
  have hcomm := hsum_uncurry.tsum_comm
  simp_rw [hsum_p, fun p => (hinner_val p).tsum_eq] at hcomm
  rw [tsum_mul_left] at hcomm
  rw [hcomm]
  field_simp [h1t_pos.ne']

-- Signed variant of lines 677–748. Absolute summability via the real norm.
theorem signed_choose {t : ℝ} (ht : ‖t‖ < 1) (m : ℕ) :
    HasSum (fun r : ℕ => ((r + m).choose m : ℝ) * t ^ r) (1 / (1 - t) ^ (m + 1)) := by
  have ht1 : t < 1 := (le_abs_self _).trans_lt ht
  induction m with
  | zero =>
    simpa [one_div] using hasSum_geometric_of_norm_lt_one ht
  | succ m ih =>
    have hgeo : HasSum (fun j : ℕ => t ^ j) (1 / (1 - t)) := by
      simpa [one_div] using hasSum_geometric_of_norm_lt_one ht
    have hnorm1 := ih.summable.norm
    have hnorm2 := hgeo.summable.norm
    have hprod_sum := summable_mul_of_summable_norm hnorm1 hnorm2

    have hprod_hasSum :
        HasSum (fun p : ℕ × ℕ => ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2)
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) := by
      have heq : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) =
          ∑' p : ℕ × ℕ, ((p.1 + m).choose m : ℝ) * t ^ p.1 * t ^ p.2 := by
        rw [← ih.tsum_eq, ← hgeo.tsum_eq, tsum_mul_tsum_of_summable_norm hnorm1 hnorm2]
      rw [heq]
      exact hprod_sum.hasSum
    let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
      { toFun := fun s => (s.2.val, s.1 - s.2.val)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
        left_inv := fun ⟨r, i⟩ => by
          have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
          have hr : i.val + (r - i.val) = r := by omega
          exact Sigma.ext hr ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
        right_inv := fun ⟨a, b⟩ => by simp }
    have hsigma_hasSum :
        HasSum (fun s : Σ r : ℕ, Fin (r + 1) =>
          ((s.2.val + m).choose m : ℝ) * t ^ s.2.val * t ^ (s.1 - s.2.val))
          ((1 / (1 - t) ^ (m + 1)) * (1 / (1 - t))) :=
      (e.hasSum_iff).mpr hprod_hasSum
    have hfiber : ∀ r : ℕ,
        HasSum (fun i : Fin (r + 1) => ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val))
          (((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r) := by
      intro r
      convert hasSum_fintype (fun i : Fin (r + 1) =>
        ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val)) using 1
      have hfin :
          ∑ i : Fin (r + 1), ((i.val + m).choose m : ℝ) * t ^ i.val * t ^ (r - i.val) =
          (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) * t ^ r := by
        rw [Finset.sum_mul, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      rw [hfin]
      have hhs : (∑ i ∈ Finset.range (r + 1), ((i + m).choose m : ℝ)) =
          ((r + (m + 1)).choose (m + 1) : ℝ) := by
        have h := hockey_stick m r
        have h1 : r + m + 1 = r + (m + 1) := by omega
        rw [h1] at h
        exact_mod_cast h
      rw [hhs]
    have hres := hsigma_hasSum.sigma hfiber
    have hval : (1 / (1 - t) ^ (m + 1)) * (1 / (1 - t)) = 1 / (1 - t) ^ (m + 1 + 1) := by
      have h1t : 1 - t ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [h1t]
      ring
    rwa [hval] at hres

/-! ### Part 6: Term-by-Term Differentiation and Main Theorem -/

private lemma nat_le_ten_mul_pow (k : ℕ) : (k : ℝ) ≤ 10 * (11 / 10 : ℝ) ^ k := by
  have hb := one_add_mul_le_pow (a := (1 / 10 : ℝ)) (by norm_num) k
  have h1 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
  rw [h1] at hb
  linarith

private lemma a_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1 / 8) (n : ℕ) :
    a n x ≤ (25 / 4 : ℝ) ^ n := by
  let b (i : ℕ) : ℝ := (1 / 4 : ℝ) ^ i * n.choose i
  have hb : ∑ i ∈ Finset.range (n + 1), b i = (5 / 4 : ℝ) ^ n := by
    have h := add_pow (1 / 4 : ℝ) 1 n
    norm_num only [one_pow, mul_one, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
    exact h.symm
  have hterm (i j : ℕ) :
      (((n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i : ℕ) : ℝ) * x ^ (i + j) ≤
      (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
    push_cast
    have hc1 : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
    have hc2 : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
    have hc3 : ((i + j).choose i : ℝ) ≤ 2 ^ (i + j) := by
      exact_mod_cast Nat.choose_le_two_pow (i + j) i
    have hxpow : x ^ (i + j) ≤ (1 / 8 : ℝ) ^ (i + j) := pow_le_pow_left₀ hx hsmall _
    have h28 : (2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j) = (1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ j := by
      rw [← mul_pow, pow_add]; norm_num
    calc
      (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 * ((i + j).choose i : ℝ) * x ^ (i + j)
          ≤ ((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ)) *
              ((2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j)) := by
            have h1 : (n.choose i : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (n.choose i : ℝ) := by
              rw [sq]; gcongr
            have h2 : (n.choose j : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (n.choose j : ℝ) := by
              rw [sq]; gcongr
            have h3 : ((i + j).choose i : ℝ) * x ^ (i + j) ≤ (2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j) := by
              gcongr
            have h12 : (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 ≤
                ((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ)) := by
              gcongr
            calc
              (n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2 * ((i + j).choose i : ℝ) * x ^ (i + j)
                  = ((n.choose i : ℝ) ^ 2 * (n.choose j : ℝ) ^ 2) * (((i + j).choose i : ℝ) * x ^ (i + j)) := by ring
              _ ≤ (((2 : ℝ) ^ n * (n.choose i : ℝ)) * ((2 : ℝ) ^ n * (n.choose j : ℝ))) *
                    ((2 : ℝ) ^ (i + j) * (1 / 8 : ℝ) ^ (i + j)) := by gcongr
      _ = (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
            rw [h28]; simp only [b]; ring
  unfold a
  calc
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (((n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i : ℕ) : ℝ) * x ^ (i + j)
        ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (2 : ℝ) ^ n * b i * ((2 : ℝ) ^ n * b j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((2 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1), b i) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = (25 / 4 : ℝ) ^ n := by
          rw [hb, ← mul_pow, ← pow_mul]
          rw [show (2 : ℝ) * (5 / 4) = 5 / 2 by norm_num, mul_comm n 2, pow_mul]
          norm_num

private lemma a_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ a n x := by
  unfold a; positivity

private lemma hasDerivAt_PQ_series {p q p' q' : ℝ → ℝ} {S : Set ℝ} {y₀ : ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (hy₀ : y₀ ∈ S)
    (hp_deriv : ∀ y ∈ S, HasDerivAt p (p' y) y)
    (hq_deriv : ∀ y ∈ S, HasDerivAt q (q' y) y)
    (hp_bnd : ∀ y ∈ S, 0 ≤ p y ∧ p y ≤ 7 / 360)
    (hq_bnd : ∀ y ∈ S, 0 ≤ q y ∧ q y ≤ 1 / 60)
    (hp'_bnd : ∀ y ∈ S, |p' y| ≤ 1)
    (hq'_bnd : ∀ y ∈ S, |q' y| ≤ 1) :
    HasDerivAt
      (fun y => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p y ^ z.1 * q y ^ z.2)
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p y₀ ^ (z.1 - 1) * p' y₀) * q y₀ ^ z.2 +
          p y₀ ^ z.1 * ((z.2 : ℝ) * q y₀ ^ (z.2 - 1) * q' y₀))) y₀ := by
  let g : ℕ × ℕ → ℝ → ℝ := fun z y => cCoeff z.1 z.2 * p y ^ z.1 * q y ^ z.2
  let g' : ℕ × ℕ → ℝ → ℝ := fun z y =>
    cCoeff z.1 z.2 *
      (((z.1 : ℝ) * p y ^ (z.1 - 1) * p' y) * q y ^ z.2 +
        p y ^ z.1 * ((z.2 : ℝ) * q y ^ (z.2 - 1) * q' y))
  let P0 : ℝ := 7 / 360
  let Q0 : ℝ := 1 / 60
  let u : ℕ × ℕ → ℝ := fun z =>
    |cCoeff z.1 z.2| * ((10 / P0 + 10 / Q0) * ((11 / 10 : ℝ) * P0) ^ z.1 * ((11 / 10 : ℝ) * Q0) ^ z.2)
  have hu_sum : Summable u := by
    have hP0 : 0 ≤ (11 / 10 : ℝ) * P0 := by norm_num [P0]
    have hQ0 : 0 ≤ (11 / 10 : ℝ) * Q0 := by norm_num [Q0]
    have h4Q : 4 * ((11 / 10 : ℝ) * Q0) < 1 := by norm_num [Q0]
    have h32P : 32 * ((11 / 10 : ℝ) * P0) / (1 - 4 * ((11 / 10 : ℝ) * Q0)) ^ 2 < 1 := by
      norm_num [P0, Q0]
    have hbase := summable_abs_cCoeff_mul hP0 hQ0 h4Q h32P
    have hmul := hbase.mul_left (10 / P0 + 10 / Q0)
    have heq : (fun z : ℕ × ℕ => (10 / P0 + 10 / Q0) *
          (|cCoeff z.1 z.2| * ((11 / 10 : ℝ) * P0) ^ z.1 * ((11 / 10 : ℝ) * Q0) ^ z.2)) = u := by
      ext z; simp only [u]; ring
    rwa [← heq]
  have hderiv : ∀ z : ℕ × ℕ, ∀ y ∈ S, HasDerivAt (g z) (g' z y) y := by
    intro ⟨k, s⟩ y hy
    have hpk : HasDerivAt (fun w => p w ^ k) ((k : ℝ) * p y ^ (k - 1) * p' y) y :=
      (hp_deriv y hy).pow k
    have hqs : HasDerivAt (fun w => q w ^ s) ((s : ℝ) * q y ^ (s - 1) * q' y) y :=
      (hq_deriv y hy).pow s
    have hprod := (hpk.mul hqs).const_mul (cCoeff k s)
    have hfun : (fun w => cCoeff k s * ((fun w => p w ^ k) * fun w => q w ^ s) w) = g (k, s) := by
      ext w; simp only [g, Pi.mul_apply]; ring
    rw [hfun] at hprod
    exact hprod.congr_deriv (by simp only [g'])
  have hnorm : ∀ z : ℕ × ℕ, ∀ y ∈ S, ‖g' z y‖ ≤ u z := by
    intro ⟨k, s⟩ y hy
    obtain ⟨hp0, hpmax⟩ := hp_bnd y hy
    obtain ⟨hq0, hqmax⟩ := hq_bnd y hy
    have hp' := hp'_bnd y hy
    have hq' := hq'_bnd y hy
    rw [Real.norm_eq_abs]
    simp only [g', u]
    rw [abs_mul]
    have hterm1 : |((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s| ≤
        (10 / P0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      cases k with
      | zero =>
        simp
        positivity
      | succ k' =>
        have hP0pos : (0 : ℝ) < P0 := by norm_num [P0]
        have h1 : |p y ^ k'| ≤ P0 ^ k' := by
          rw [abs_of_nonneg (pow_nonneg hp0 _)]
          exact pow_le_pow_left₀ hp0 hpmax _
        have h2 : |q y ^ s| ≤ Q0 ^ s := by
          rw [abs_of_nonneg (pow_nonneg hq0 _)]
          exact pow_le_pow_left₀ hq0 hqmax _
        have h3 : Q0 ^ s ≤ ((11 / 10 : ℝ) * Q0) ^ s :=
          pow_le_pow_left₀ (by norm_num [Q0]) (by norm_num [Q0]) _
        have hk := nat_le_ten_mul_pow (k' + 1)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          ((k' + 1 : ℕ) : ℝ) * |p y ^ (k' + 1 - 1)| * |p' y| * |q y ^ s|
              ≤ (10 * (11 / 10 : ℝ) ^ (k' + 1)) * P0 ^ k' * 1 * ((11 / 10 : ℝ) * Q0) ^ s := by
                have h23 : |q y ^ s| ≤ ((11 / 10 : ℝ) * Q0) ^ s := h2.trans h3
                simp only [Nat.add_sub_cancel]
                gcongr
          _ = (10 / P0) * ((11 / 10 : ℝ) * P0) ^ (k' + 1) * ((11 / 10 : ℝ) * Q0) ^ s := by
                rw [mul_pow (11 / 10 : ℝ) P0, pow_succ P0 k']
                field_simp [hP0pos.ne']
    have hterm2 : |p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y)| ≤
        (10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      cases s with
      | zero =>
        simp
        positivity
      | succ s' =>
        have hQ0pos : (0 : ℝ) < Q0 := by norm_num [Q0]
        have h1 : |p y ^ k| ≤ P0 ^ k := by
          rw [abs_of_nonneg (pow_nonneg hp0 _)]
          exact pow_le_pow_left₀ hp0 hpmax _
        have h2 : P0 ^ k ≤ ((11 / 10 : ℝ) * P0) ^ k :=
          pow_le_pow_left₀ (by norm_num [P0]) (by norm_num [P0]) _
        have h3 : |q y ^ s'| ≤ Q0 ^ s' := by
          rw [abs_of_nonneg (pow_nonneg hq0 _)]
          exact pow_le_pow_left₀ hq0 hqmax _
        have hs := nat_le_ten_mul_pow (s' + 1)
        have hsn : |((s' + 1 : ℕ) : ℝ)| = ((s' + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, abs_mul, hsn]
        calc
          |p y ^ k| * (((s' + 1 : ℕ) : ℝ) * |q y ^ (s' + 1 - 1)| * |q' y|)
              ≤ ((11 / 10 : ℝ) * P0) ^ k * ((10 * (11 / 10 : ℝ) ^ (s' + 1)) * Q0 ^ s' * 1) := by
                have h12 : |p y ^ k| ≤ ((11 / 10 : ℝ) * P0) ^ k := h1.trans h2
                simp only [Nat.add_sub_cancel]
                gcongr
          _ = (10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ (s' + 1) := by
                rw [mul_pow (11 / 10 : ℝ) Q0, pow_succ Q0 s']
                field_simp [hQ0pos.ne']
    have htri := abs_add_le
      (((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s)
      (p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y))
    have hsum_le :
        |((k : ℝ) * p y ^ (k - 1) * p' y) * q y ^ s + p y ^ k * ((s : ℝ) * q y ^ (s - 1) * q' y)| ≤
        (10 / P0 + 10 / Q0) * ((11 / 10 : ℝ) * P0) ^ k * ((11 / 10 : ℝ) * Q0) ^ s := by
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  have hg0_sum : Summable (fun z : ℕ × ℕ => g z y₀) := by
    obtain ⟨hp0, hpmax⟩ := hp_bnd y₀ hy₀
    obtain ⟨hq0, hqmax⟩ := hq_bnd y₀ hy₀
    have h4Q : 4 * q y₀ < 1 := by linarith
    have h32P : 32 * p y₀ / (1 - 4 * q y₀) ^ 2 < 1 := by
      have hd : (14 / 15 : ℝ) ≤ 1 - 4 * q y₀ := by linarith
      have hd2 : (14 / 15 : ℝ) ^ 2 ≤ (1 - 4 * q y₀) ^ 2 := by nlinarith
      rw [div_lt_one (by positivity)]
      nlinarith
    have habs := summable_abs_cCoeff_mul hp0 hq0 h4Q h32P
    refine Summable.of_abs ?_
    have heq : (fun z : ℕ × ℕ => |g z y₀|) =
        (fun z : ℕ × ℕ => |cCoeff z.1 z.2| * p y₀ ^ z.1 * q y₀ ^ z.2) := by
      ext z
      simp only [g, abs_mul, abs_of_nonneg (pow_nonneg hp0 _), abs_of_nonneg (pow_nonneg hq0 _)]
    rwa [heq]
  exact hasDerivAt_tsum_of_isPreconnected hu_sum hS_open hS_conn hderiv hnorm hy₀ hg0_sum hy₀

private theorem target_proof :
    let F (j : ℝ) := ∑' n : ℕ, a n (1 / (j + 2)) / j ^ n
    ∀ j : ℝ, 8 < j →
      HasDerivAt F ((j * F j - 2 * (j ^ 2 + j + 1) *
        (∑' n : ℕ, (n : ℝ) * (a n (1 / (j + 2)) / j ^ n))) / (j * (j + 1) * (j + 2))) j := by
  intro F j₀ hj₀
  let x₀ : ℝ := 1 / (j₀ + 2)
  have hx₀0 : 0 ≤ x₀ := by unfold x₀; positivity
  have hx₀10 : x₀ ≤ 1 / 10 := by
    unfold x₀
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hj0_pos : 0 < j₀ := by linarith
  have hj0_sub : j₀ - 1 ≠ 0 := by linarith
  have hj0_add1 : j₀ + 1 ≠ 0 := by linarith
  have hj0_add2 : j₀ + 2 ≠ 0 := by linarith
  let p₁ : ℝ → ℝ := fun j => Pfn (1 / j) (1 / (j + 2))
  let q₁ : ℝ → ℝ := fun j => Qfn (1 / j) (1 / (j + 2))
  let p₁' : ℝ → ℝ := fun j => -(2 * j ^ 2 + 2 * j + 2) / ((j - 1) ^ 3 * (j + 2) ^ 2)
  let q₁' : ℝ → ℝ := fun j => -(2 * j ^ 2 + 2 * j + 2) / ((j - 1) ^ 2 * (j + 2) ^ 3)
  have hp₁_eq : ∀ j : ℝ, 8 < j → p₁ j = j / ((j - 1) ^ 2 * (j + 2)) := by
    intro j hj
    unfold p₁ Pfn
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith, show j + 2 ≠ 0 by linarith]
  have hq₁_eq : ∀ j : ℝ, 8 < j → q₁ j = (j + 1) / ((j - 1) * (j + 2) ^ 2) := by
    intro j hj
    unfold q₁ Qfn
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith, show j + 2 ≠ 0 by linarith]
    ring
  have hp₁_deriv : ∀ j ∈ Set.Ioo (8 : ℝ) (j₀ + 1), HasDerivAt p₁ (p₁' j) j := by
    intro j hj
    have hj8 : 8 < j := hj.1
    have hjm1 : 0 < j - 1 := by linarith
    have hjp2 : 0 < j + 2 := by linarith
    have hnum : HasDerivAt (fun w : ℝ => w) 1 j := hasDerivAt_id j
    have h1 : HasDerivAt (fun w : ℝ => (w - 1) ^ 2) (2 * (j - 1) ^ (2 - 1) * 1) j :=
      ((hasDerivAt_id j).sub_const 1).pow 2
    have h2 : HasDerivAt (fun w : ℝ => w + 2) 1 j := (hasDerivAt_id j).add_const 2
    have hden : HasDerivAt (fun w : ℝ => (w - 1) ^ 2 * (w + 2))
        ((2 * (j - 1) ^ 1 * 1) * (j + 2) + (j - 1) ^ 2 * 1) j := by
      have hm := h1.mul h2
      have hfn : ((fun w : ℝ => (w - 1) ^ 2) * fun w : ℝ => w + 2) = fun w => (w - 1) ^ 2 * (w + 2) := rfl
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
    have hdiv := hnum.div hden (by positivity : (j - 1) ^ 2 * (j + 2) ≠ 0)
    have hcongr : p₁ =ᶠ[𝓝 j] fun w => w / ((w - 1) ^ 2 * (w + 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hj8] with w hw using hp₁_eq w hw
    refine (hdiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
    unfold p₁'
    field_simp [hjm1.ne', hjp2.ne']
    ring
  have hq₁_deriv : ∀ j ∈ Set.Ioo (8 : ℝ) (j₀ + 1), HasDerivAt q₁ (q₁' j) j := by
    intro j hj
    have hj8 : 8 < j := hj.1
    have hjm1 : 0 < j - 1 := by linarith
    have hjp2 : 0 < j + 2 := by linarith
    have hnum : HasDerivAt (fun w : ℝ => w + 1) 1 j := (hasDerivAt_id j).add_const 1
    have h1 : HasDerivAt (fun w : ℝ => w - 1) 1 j := (hasDerivAt_id j).sub_const 1
    have h2 : HasDerivAt (fun w : ℝ => (w + 2) ^ 2) (2 * (j + 2) ^ (2 - 1) * 1) j :=
      ((hasDerivAt_id j).add_const 2).pow 2
    have hden : HasDerivAt (fun w : ℝ => (w - 1) * (w + 2) ^ 2)
        (1 * (j + 2) ^ 2 + (j - 1) * (2 * (j + 2) ^ 1 * 1)) j := by
      have hm := h1.mul h2
      have hfn : ((fun w : ℝ => w - 1) * fun w : ℝ => (w + 2) ^ 2) = fun w => (w - 1) * (w + 2) ^ 2 := rfl
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
    have hdiv := hnum.div hden (by positivity : (j - 1) * (j + 2) ^ 2 ≠ 0)
    have hcongr : q₁ =ᶠ[𝓝 j] fun w => (w + 1) / ((w - 1) * (w + 2) ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hj8] with w hw using hq₁_eq w hw
    refine (hdiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
    unfold q₁'
    field_simp [hjm1.ne', hjp2.ne']
    ring
  have hH₁_deriv := hasDerivAt_PQ_series
    (p := p₁) (q := q₁) (p' := p₁') (q' := q₁') (S := Set.Ioo 8 (j₀ + 1)) (y₀ := j₀)
    isOpen_Ioo isPreconnected_Ioo ⟨hj₀, by linarith⟩ hp₁_deriv hq₁_deriv
    (fun j hj => by
      have h1 : (0 : ℝ) ≤ 1 / j := by have := hj.1; positivity
      have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by have := hj.1; positivity
      have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      exact ⟨(PQ_bounds h1 h2 h3 h4).1, (PQ_bounds h1 h2 h3 h4).2.1⟩)
    (fun j hj => by
      have h1 : (0 : ℝ) ≤ 1 / j := by have := hj.1; positivity
      have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by have := hj.1; positivity
      have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith [hj.1]) (by norm_num)]; linarith [hj.1]
      exact ⟨(PQ_bounds h1 h2 h3 h4).2.2.1, (PQ_bounds h1 h2 h3 h4).2.2.2⟩)
    (fun j hj => by
      have hj8 : 8 < j := hj.1
      have hjm1 : 0 < j - 1 := by linarith
      have hjp2 : 0 < j + 2 := by linarith
      unfold p₁'
      rw [abs_div, abs_neg, abs_of_pos (by nlinarith : (0 : ℝ) < 2 * j ^ 2 + 2 * j + 2),
        abs_of_pos (by positivity : (0 : ℝ) < (j - 1) ^ 3 * (j + 2) ^ 2)]
      rw [div_le_one (by positivity)]
      have hc1 : (7 : ℝ) ^ 2 ≤ (j - 1) ^ 2 := by nlinarith
      have hc2 : (7 : ℝ) ^ 3 ≤ (j - 1) ^ 3 := by nlinarith
      have hc3 : 2 * j ^ 2 + 2 * j + 2 ≤ 3 * (j + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (j + 2)])
    (fun j hj => by
      have hj8 : 8 < j := hj.1
      have hjm1 : 0 < j - 1 := by linarith
      have hjp2 : 0 < j + 2 := by linarith
      unfold q₁'
      rw [abs_div, abs_neg, abs_of_pos (by nlinarith : (0 : ℝ) < 2 * j ^ 2 + 2 * j + 2),
        abs_of_pos (by positivity : (0 : ℝ) < (j - 1) ^ 2 * (j + 2) ^ 3)]
      rw [div_le_one (by positivity)]
      have hc1 : (7 : ℝ) ^ 2 ≤ (j - 1) ^ 2 := by nlinarith
      have hc2 : (10 : ℝ) * (j + 2) ^ 2 ≤ (j + 2) ^ 3 := by nlinarith [sq_nonneg (j + 2)]
      have hc3 : 2 * j ^ 2 + 2 * j + 2 ≤ 3 * (j + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (j + 2)])
  let p₂ : ℝ → ℝ := fun t => Pfn t x₀
  let q₂ : ℝ → ℝ := fun t => Qfn t x₀
  let p₂' : ℝ → ℝ := fun t => x₀ * (1 + t) / (1 - t) ^ 3
  let q₂' : ℝ → ℝ := fun t => x₀ * (1 - x₀) / (1 - t) ^ 2
  have hp₂_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7), HasDerivAt p₂ (p₂' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun w : ℝ => w * x₀) (1 * x₀) t := (hasDerivAt_id t).mul_const x₀
    have hsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun w => 1 - w := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t := hsub.pow 2
    have hdiv := h1.div h2 (by positivity : (1 - t) ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    unfold p₂'
    field_simp [h1t.ne']
    ring
  have hq₂_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7), HasDerivAt q₂ (q₂' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun w : ℝ => w * x₀ * (1 - x₀)) (1 * (x₀ * (1 - x₀))) t := by
      have : (fun w : ℝ => w * x₀ * (1 - x₀)) = (fun w : ℝ => w * (x₀ * (1 - x₀))) := by ext w; ring
      rw [this]
      exact (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun w : ℝ => 1 - w) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun w => 1 - w := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    have hdiv := h1.div h2 h1t.ne'
    refine hdiv.congr_deriv ?_
    unfold q₂'
    field_simp [h1t.ne']
    ring
  have ht0_mem : 1 / j₀ ∈ Set.Ioo (0 : ℝ) (1 / 7) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ hj0_pos (by norm_num)]
    linarith
  have hH₂_deriv := hasDerivAt_PQ_series
    (p := p₂) (q := q₂) (p' := p₂') (q' := q₂') (S := Set.Ioo (0 : ℝ) (1 / 7)) (y₀ := 1 / j₀)
    isOpen_Ioo isPreconnected_Ioo ht0_mem hp₂_deriv hq₂_deriv
    (fun t ht => ⟨(PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).1, (PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.1⟩)
    (fun t ht => ⟨(PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.2.1, (PQ_bounds ht.1.le ht.2.le hx₀0 hx₀10).2.2.2⟩)
    (fun t ht => by
      unfold p₂'
      have h1t : (6 / 7 : ℝ) < 1 - t := by linarith [ht.2]
      have h1t_pos : (0 : ℝ) < 1 - t := by linarith
      rw [abs_div, abs_of_nonneg (by nlinarith [ht.1] : 0 ≤ x₀ * (1 + t)),
        abs_of_pos (by positivity : 0 < (1 - t) ^ 3)]
      rw [div_le_one (by positivity)]
      have hc1 : (6 / 7 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
      have hc2 : (6 / 7 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := by nlinarith
      nlinarith [ht.1, ht.2])
    (fun t ht => by
      unfold q₂'
      have h1t : (6 / 7 : ℝ) < 1 - t := by linarith [ht.2]
      have h1t_pos : (0 : ℝ) < 1 - t := by linarith
      rw [abs_div, abs_of_nonneg (by nlinarith : 0 ≤ x₀ * (1 - x₀)),
        abs_of_pos (by positivity : 0 < (1 - t) ^ 2)]
      rw [div_le_one (by positivity)]
      nlinarith [ht.1, ht.2])
  let α : ℝ := -2 * (j₀ ^ 2 + j₀ + 1) / (j₀ ^ 2 * (j₀ + 1) * (j₀ + 2))
  have hp_ratio : p₁' j₀ = α * p₂' (1 / j₀) := by
    unfold p₁' p₂' α x₀
    field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
  have hq_ratio : q₁' j₀ = α * q₂' (1 / j₀) := by
    unfold q₁' q₂' α x₀
    field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
    ring
  have hderiv_rel :
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₁ j₀ ^ (z.1 - 1) * p₁' j₀) * q₁ j₀ ^ z.2 +
          p₁ j₀ ^ z.1 * ((z.2 : ℝ) * q₁ j₀ ^ (z.2 - 1) * q₁' j₀))) =
      α * (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₂ (1 / j₀) ^ (z.1 - 1) * p₂' (1 / j₀)) * q₂ (1 / j₀) ^ z.2 +
          p₂ (1 / j₀) ^ z.1 * ((z.2 : ℝ) * q₂ (1 / j₀) ^ (z.2 - 1) * q₂' (1 / j₀)))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun ⟨k, s⟩ => ?_
    have hp_eq : p₁ j₀ = p₂ (1 / j₀) := rfl
    have hq_eq : q₁ j₀ = q₂ (1 / j₀) := rfl
    rw [hp_eq, hq_eq, hp_ratio, hq_ratio]
    ring
  have hG₂_deriv :
      HasDerivAt (fun t : ℝ => ∑' n : ℕ, a n x₀ * t ^ n)
        (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1)) (1 / j₀) := by
    let uG : ℕ → ℝ := fun n => (n : ℝ) * (25 / 4 : ℝ) ^ n * (1 / 7 : ℝ) ^ (n - 1)
    have huG : Summable uG := by
      have hdom : Summable (fun n : ℕ => 70 * ((11 / 10 : ℝ) * (25 / 4) * (1 / 7)) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 70
      refine Summable.of_nonneg_of_le (fun n => by unfold uG; positivity) (fun n => ?_) hdom
      cases n with
      | zero => simp [uG]
      | succ n' =>
        unfold uG
        have hn := nat_le_ten_mul_pow (n' + 1)
        simp only [Nat.add_sub_cancel]
        calc
          ((n' + 1 : ℕ) : ℝ) * (25 / 4 : ℝ) ^ (n' + 1) * (1 / 7 : ℝ) ^ n'
              ≤ (10 * (11 / 10 : ℝ) ^ (n' + 1)) * (25 / 4 : ℝ) ^ (n' + 1) * (1 / 7 : ℝ) ^ n' := by
                gcongr
          _ = 70 * ((11 / 10 : ℝ) * (25 / 4) * (1 / 7)) ^ (n' + 1) := by
                rw [mul_pow, mul_pow, pow_succ (1 / 7 : ℝ)]
                ring
    have hsum0 : Summable (fun n : ℕ => a n x₀ * (1 / j₀) ^ n) := by
      have hdom : Summable (fun n : ℕ => ((25 / 4 : ℝ) * (1 / 7)) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (a_nonneg hx₀0 n) (by positivity)) (fun n => ?_) hdom
      rw [mul_pow]
      have ha := a_bound hx₀0 (by linarith) n
      have ht : (1 / j₀) ^ n ≤ (1 / 7 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) ht0_mem.2.le _
      gcongr
    have hderiv_n : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7),
        HasDerivAt (fun w : ℝ => a n x₀ * w ^ n) ((n : ℝ) * a n x₀ * t ^ (n - 1)) t := by
      intro n t _
      have h1 := ((hasDerivAt_id t).pow n).const_mul (a n x₀)
      have hfn : (fun w : ℝ => a n x₀ * (id ^ n) w) = fun w => a n x₀ * w ^ n := rfl
      rw [hfn] at h1
      exact h1.congr_deriv (by simp only [id_eq]; ring)
    have hnorm_n : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 7),
        ‖(n : ℝ) * a n x₀ * t ^ (n - 1)‖ ≤ uG n := by
      intro n t ht
      have ht0 : 0 ≤ t ^ (n - 1) := pow_nonneg ht.1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (a_nonneg hx₀0 n)) ht0)]
      unfold uG
      have ha := a_bound hx₀0 (by linarith) n
      have htpow : t ^ (n - 1) ≤ (1 / 7 : ℝ) ^ (n - 1) := pow_le_pow_left₀ ht.1.le ht.2.le _
      gcongr
    exact hasDerivAt_tsum_of_isPreconnected huG isOpen_Ioo isPreconnected_Ioo
      hderiv_n hnorm_n ht0_mem hsum0 ht0_mem
  have hH₂_eq : (fun t : ℝ => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p₂ t ^ z.1 * q₂ t ^ z.2) =ᶠ[𝓝 (1 / j₀)]
      (fun t : ℝ => (1 - t) * ∑' n : ℕ, a n x₀ * t ^ n) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0_mem] with t ht
    exact (one_sub_mul_G_eq_PQ_sum ht.1.le ht.2.le hx₀0 hx₀10).symm
  have hH₂_prod :
      HasDerivAt (fun t : ℝ => (1 - t) * ∑' n : ℕ, a n x₀ * t ^ n)
        ((-1) * (∑' n : ℕ, a n x₀ * (1 / j₀) ^ n) +
          (1 - 1 / j₀) * (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1))) (1 / j₀) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / j₀) := by
      have h := (hasDerivAt_const (1 / j₀) (1 : ℝ)).sub (hasDerivAt_id (1 / j₀))
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = fun t => 1 - t := rfl
      rw [hfn] at h
      exact h.congr_deriv (by ring)
    exact h1.mul hG₂_deriv
  have hH₂_unique :
      (∑' z : ℕ × ℕ, cCoeff z.1 z.2 *
        (((z.1 : ℝ) * p₂ (1 / j₀) ^ (z.1 - 1) * p₂' (1 / j₀)) * q₂ (1 / j₀) ^ z.2 +
          p₂ (1 / j₀) ^ z.1 * ((z.2 : ℝ) * q₂ (1 / j₀) ^ (z.2 - 1) * q₂' (1 / j₀)))) =
      -F j₀ + (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)) := by
    have hu := (hH₂_deriv.congr_of_eventuallyEq hH₂_eq.symm).unique hH₂_prod
    rw [hu]
    have hF_eq : (∑' n : ℕ, a n x₀ * (1 / j₀) ^ n) = F j₀ := by
      refine tsum_congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hS1_eq : (1 - 1 / j₀) * (∑' n : ℕ, (n : ℝ) * a n x₀ * (1 / j₀) ^ (n - 1)) =
        (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
        field_simp [hj0_pos.ne']
    rw [hF_eq, hS1_eq]
    ring
  have hH₁_eq : (fun j : ℝ => (1 - 1 / j) * F j) =ᶠ[𝓝 j₀]
      (fun j : ℝ => ∑' z : ℕ × ℕ, cCoeff z.1 z.2 * p₁ j ^ z.1 * q₁ j ^ z.2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hj₀] with j hj
    have hj8 : 8 < j := hj
    have h1 : (0 : ℝ) ≤ 1 / j := by positivity
    have h2 : 1 / j ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : (0 : ℝ) ≤ 1 / (j + 2) := by positivity
    have h4 : 1 / (j + 2) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hF : F j = ∑' n : ℕ, a n (1 / (j + 2)) * (1 / j) ^ n := by
      refine tsum_congr fun n => ?_
      rw [one_div_pow, mul_one_div]
    rw [hF]
    exact one_sub_mul_G_eq_PQ_sum h1 h2 h3 h4
  have hH₁_at : HasDerivAt (fun j : ℝ => (1 - 1 / j) * F j)
      (α * (-F j₀ + (j₀ - 1) * (∑' n : ℕ, (n : ℝ) * (a n x₀ / j₀ ^ n)))) j₀ := by
    have := hH₁_deriv.congr_of_eventuallyEq hH₁_eq
    rwa [hderiv_rel, hH₂_unique] at this
  have hF_eq_near : F =ᶠ[𝓝 j₀] fun j : ℝ => (j / (j - 1)) * ((1 - 1 / j) * F j) := by
    filter_upwards [isOpen_Ioi.mem_nhds hj₀] with j hj
    have hj8 : 8 < j := hj
    field_simp [show j ≠ 0 by linarith, show j - 1 ≠ 0 by linarith]
  have hfactor : HasDerivAt (fun j : ℝ => j / (j - 1)) (-1 / (j₀ - 1) ^ 2) j₀ := by
    have h1 : HasDerivAt (fun j : ℝ => j) 1 j₀ := hasDerivAt_id j₀
    have h2 : HasDerivAt (fun j : ℝ => j - 1) 1 j₀ := (hasDerivAt_id j₀).sub_const 1
    refine (h1.div h2 hj0_sub).congr_deriv ?_
    field_simp [hj0_sub]
    ring
  have hfinal := (hfactor.mul hH₁_at).congr_of_eventuallyEq hF_eq_near
  refine hfinal.congr_deriv ?_
  unfold α x₀
  field_simp [hj0_pos.ne', hj0_sub, hj0_add1, hj0_add2]
  ring

end Mo492147R1H1Proof
namespace SunAverage
noncomputable section
open OMA.S_mo_492147
open Mo492147R1H1Proof

def wt (P Q : ℝ) (n : ℕ × ℕ) : ℝ :=
  (-1:ℝ)^n.2 * ((2*n.1).choose n.1 : ℝ) * ((2*n.1+n.2).choose n.2 : ℝ) *
  P^n.1 * Q^n.2

def P (z : ℝ) := z * (z / (1+2*z)) / (1-z)^2
def Q (z : ℝ) := z * (z / (1+2*z)) * (1 - z / (1+2*z)) / (1-z)
def F (z : ℝ) := ∑' n : ℕ, a n (z / (1+2*z)) * z^n

theorem h1_input {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) :
    (0 ≤ P z ∧ P z ≤ 7/360 ∧ 0 ≤ Q z ∧ Q z ≤ 1/60) ∧
    (1-z)*F z = ∑' n : ℕ × ℕ, wt (P z) (Q z) n * (coeff n.1 n.2 : ℝ) := by
  have hx : z / (1+2*z) ≤ 1/10 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have ht : z ≤ 1/7 := by linarith
  refine ⟨PQ_bounds hz ht (by positivity) hx, ?_⟩
  unfold F
  rw [one_sub_mul_G_eq_PQ_sum hz ht (by positivity) hx]
  refine tsum_congr fun n => ?_
  unfold cCoeff wt
  rw [Nat.cast_mul, Nat.cast_mul]
  change _ = _ * (dCoeff n.1 n.2 : ℝ)
  unfold P Q Pfn Qfn
  ring

def major (n : ℕ × ℕ) :=
  ((2*n.1+n.2).choose n.2 : ℝ) * (32 * (7/360:ℝ))^n.1 * (4 * (1/60:ℝ))^n.2

theorem major_sum : Summable major := by
  unfold major
  exact summable_choose_weighted (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end SunAverage


-- Central
namespace SunAverage
open Finset
noncomputable section

def cb (i : ℕ) : ℝ := i.centralBinom
theorem cb_bound (i : ℕ) : cb i ≤ 4^i := by
  unfold cb
  exact_mod_cast Nat.centralBinom_le_four_pow i

theorem cb_succ (i : ℕ) : ((i:ℝ)+1) * cb (i+1) = (4*i+2:ℝ) * cb i := by
  have h := Nat.succ_mul_centralBinom_succ i
  unfold cb
  rw [show (4*i+2:ℝ) = 2*(2*i+1:ℝ) by ring]
  exact_mod_cast h

theorem conv (n : ℕ) : ∑ i ∈ range (n+1), cb i * cb (n-i) = 4^n := by
  induction n with
  | zero => norm_num [cb, Nat.centralBinom]
  | succ n ih =>
    have hl : (∑ i ∈ range (n+1+1), (i:ℝ) * cb i * cb (n+1-i)) =
        ∑ i ∈ range (n+1), (4*i+2:ℝ) * cb i * cb (n-i) := by
      rw [sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
        Nat.succ_sub_succ_eq_sub, cb_succ]
    have hr : (∑ i ∈ range (n+1+1), cb i * ((↑(n+1-i : ℕ):ℝ) * cb (n+1-i))) =
        ∑ i ∈ range (n+1), cb i * ((4*↑(n-i : ℕ)+2:ℝ) * cb (n-i)) := by
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show n+1-i = n-i+1 by omega, Nat.cast_add, Nat.cast_one, cb_succ]
    apply mul_left_cancel₀ (show ((n:ℝ)+1) ≠ 0 by positivity)
    calc
      _ = (∑ i ∈ range (n+1+1), (i:ℝ) * cb i * cb (n+1-i)) +
          ∑ i ∈ range (n+1+1), cb i * ((↑(n+1-i : ℕ):ℝ) * cb (n+1-i)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.cast_add, Nat.cast_one]
        ring
      _ = ((n:ℝ)+1) * 4 * (∑ i ∈ range (n+1), cb i * cb (n-i)) := by
        rw [hl, hr, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
        ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem cb_sum {h : ℝ} (hh : 4*|h| < 1) :
    Summable (fun n => cb n * h^n) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) hh) fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ cb n by unfold cb; positivity), mul_pow]
  exact mul_le_mul_of_nonneg_right (cb_bound n) (by positivity)

theorem cb_generate {h : ℝ} (hh : 4*|h| ≤ 28/45) :
    (∑' n, cb n * h^n) = 1 / Real.sqrt (1 - 4*h) := by
  have hr : 4*|h| < 1 := by linarith
  have hs := cb_sum hr
  have hsq : (∑' n, cb n * h^n)^2 = 1/(1-4*h) := by
    have hg := hasSum_geometric_of_norm_lt_one
      (show ‖4*h‖ < 1 by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (4:ℝ)>0)]; exact hr)
    rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.norm hs.norm,
        one_div, ← hg.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← conv, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hpow : h^i * h^(n-i) = h^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    calc
      _ = (cb i * cb (n-i)) * (h^i * h^(n-i)) := by ring
      _ = _ := by rw [hpow]
  have hsmall (n : ℕ) : cb (n+1) ≤ 2 * 4^n := by
    induction n with
    | zero => norm_num [cb, Nat.centralBinom]
    | succ n ih =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1:ℕ)+1 by positivity)
      rw [cb_succ]
      apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
      push_cast
      rw [pow_succ]
      nlinarith [show (0:ℝ) < 4^n by positivity]
  have hg := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (2*|h|)
  have hb : ‖∑' n : ℕ, cb (n+1) * h^(n+1)‖ ≤ 2*|h| * (1-4*|h|)⁻¹ := by
    rw [← hg.tsum_eq]
    have hn : Summable (fun n : ℕ => ‖cb (n+1) * h^(n+1)‖) :=
      ((summable_nat_add_iff 1).mpr hs).norm
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ hg.summable)
    intro n
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cb (n+1) by unfold cb; positivity), mul_pow, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right (hsmall n) (by positivity)) (le_of_eq (by ring))
  have hpos : 0 < ∑' n, cb n * h^n := by
    have hlt : 2*|h| * (1-4*|h|)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith : 0 < 1 - 4*|h|)]
      linarith
    rw [hs.tsum_eq_zero_add]
    rw [Real.norm_eq_abs] at hb
    have h0 : cb 0 = 1 := by norm_num [cb, Nat.centralBinom]
    rw [h0, pow_zero]
    linarith [(abs_le.mp hb).1]
  have hm : 0 < 1-4*h := by linarith [le_abs_self h]
  apply (sq_eq_sq₀ hpos.le (by positivity)).mp
  rw [hsq, div_pow, one_pow, Real.sq_sqrt hm.le]

end
end SunAverage

-- Exchange
namespace SunAverage
open MeasureTheory Filter
open scoped Real Topology
noncomputable section

def term (z : ℝ) (n : ℕ × ℕ) (p : ℝ × ℝ) :=
    wt (P z) (Q z) n * moment n.1 n.2 p

theorem domination {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (n : ℕ × ℕ) (p : ℝ × ℝ) :
    ‖term z n p‖ ≤ major n := by
  obtain ⟨hp, hpu, hq, hqu⟩ := (h1_input hz hu).1
  have hw : ((2*n.1).choose n.1 : ℝ) ≤ 4^n.1 := by
    exact_mod_cast Nat.centralBinom_le_four_pow n.1
  rw [term, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (moment_le _ _ _) (norm_nonneg _)) ?_
  unfold wt
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_nonneg hq, Nat.abs_cast]
  calc
    _ ≤ (4:ℝ)^n.1 * ((2*n.1+n.2).choose n.2 : ℝ) *
        (7/360:ℝ)^n.1 * (1/60:ℝ)^n.2 * (8^n.1 * 4^n.2) := by gcongr
    _ = _ := by
      unfold major
      rw [show (32:ℝ) = 4*8 by norm_num]
      simp only [mul_pow]
      ring

theorem term_int (z : ℝ) (n : ℕ × ℕ) : Integrable (term z n) tor :=
  (int_moment _ _).const_mul _

theorem has_major {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) :
    Summable (fun n : ℕ × ℕ => ∫ p, ‖term z n p‖ ∂tor) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) (major_sum.mul_left (tor.real Set.univ))
  have hb := integral_mono (term_int z n).norm
    (integrable_const (μ := tor) (major n)) (domination hz hu n)
  simpa only [integral_const, smul_eq_mul] using hb

theorem exchange {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) :
    (∫ p, ∑' n, term z n p ∂tor) = area * ((1-z) * F z) := by
  rw [← integral_tsum_of_summable_integral_norm (term_int z) (has_major hz hu),
    (h1_input hz hu).2, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold term
  rw [integral_const_mul, tor_CT]
  ring

theorem term_sum {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (p : ℝ × ℝ) :
    Summable (fun n => term z n p) :=
  Summable.of_norm_bounded major_sum fun n => domination hz hu n p

end
end SunAverage

-- Representation
namespace SunAverage
open MeasureTheory
noncomputable section

def W (z : ℝ) := 1+2*z
def S (z U V : ℝ) := ((1-z)*W z^2 + z^2*(1+z)*U)^2 - 4*z^2*W z^3*(U+V)
def ker (z : ℝ) (p : ℝ × ℝ) := W z / Real.sqrt (S z (u p.1) (v p.1 p.2))
def b (z U : ℝ) := 1 + Q z * U
def h (z U V : ℝ) := P z * (U + V) / (b z U)^2

theorem par_bounds {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (p : ℝ × ℝ) :
    1 ≤ b z (u p.1) ∧ ‖-(Q z * u p.1)‖ < 1 ∧
      4 * |h z (u p.1) (v p.1 p.2)| ≤ 28/45 := by
  obtain ⟨hp, hpu, hq, hqu⟩ := (h1_input hz hu).1
  obtain ⟨hx, hxu⟩ := u_range p.1
  have hb : 1 ≤ b z (u p.1) := le_add_of_nonneg_right (mul_nonneg hq hx)
  have hw : |u p.1 + v p.1 p.2| ≤ 8 := by
    simpa [moment, Real.norm_eq_abs] using moment_le 1 0 p
  refine ⟨hb, ?_, ?_⟩
  · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq hx)]
    nlinarith [mul_le_mul hqu hxu hx (by norm_num)]
  · rw [h, abs_div, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sq_nonneg (b z (u p.1)))]
    have hd : 1 ≤ b z (u p.1)^2 := by nlinarith
    have ha := div_le_self (show 0 ≤ P z * |u p.1 + v p.1 p.2| by positivity) hd
    linarith [mul_le_mul hpu hw (abs_nonneg _) (by norm_num)]

theorem S_factor {z U V : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (hb : 1 ≤ b z U) :
    S z U V = ((1-z)*W z^2*b z U)^2 * (1-4*h z U V) := by
  have hn : b z U ≠ 0 := by linarith
  have hm : 0 < 1-z := by linarith
  have he : (1-z)*W z^2 * b z U = (1-z)*W z^2 + z^2*(1+z)*U := by
    unfold b W Q
    field_simp
    ring
  have hp : (1-z)^2 * W z^4 * P z = z^2 * W z^3 := by
    unfold W P
    field_simp
  unfold S h
  rw [← he]
  field_simp [hn]
  linear_combination 4 * (U + V) * hp

theorem S_pos {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (p : ℝ × ℝ) :
    0 < S z (u p.1) (v p.1 p.2) := by
  obtain ⟨hb, _, hh⟩ := par_bounds hz hu p
  have hm : 0 < 1-z := by linarith
  have hc : 0 < b z (u p.1) := by linarith
  rw [S_factor hz hu hb]
  apply mul_pos
  · unfold W; positivity
  · linarith [le_abs_self (h z (u p.1) (v p.1 p.2))]

theorem inner_series {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8)
    (p : ℝ × ℝ) (k : ℕ) :
    (∑' l : ℕ, term z (k,l) p) =
    (1 / b z (u p.1)) * (cb k * h z (u p.1) (v p.1 p.2)^k) := by
  obtain ⟨hb, hq, _⟩ := par_bounds hz hu p
  have hc : b z (u p.1) ≠ 0 := by linarith
  have hs := (Mo492147R1H1Proof.signed_choose hq (2*k)).mul_left
    (cb k * (P z * (u p.1 + v p.1 p.2))^k)
  rw [sub_neg_eq_add] at hs
  refine Eq.trans (tsum_congr ?_) (hs.tsum_eq.trans ?_)
  · intro l
    have he : (2*k+l).choose l = (l+2*k).choose (2*k) := by
      rw [add_comm (2*k) l, ← Nat.choose_symm (by omega : 2*k ≤ l+2*k)]
      congr 1; omega
    simp only [term, wt, moment, cb, Nat.centralBinom_eq_two_mul_choose, he,
      show -(Q z * u p.1) = (-1:ℝ) * (Q z * u p.1) by ring, mul_pow]
    ring
  · change _ * (1 / b z (u p.1) ^ (2*k+1)) = _
    unfold h
    rw [div_pow, ← pow_mul, pow_succ]
    field_simp [hc]

theorem integrand_sum {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) (p : ℝ × ℝ) :
    (∑' n, term z n p) = ((1-z)*W z) * ker z p := by
  obtain ⟨hb, _, hh⟩ := par_bounds hz hu p
  have hm : 0 < 1-z := by linarith
  have hw : 0 < W z := by unfold W; positivity
  have hc : 0 < b z (u p.1) := by linarith
  have ht : 0 < 1-4*h z (u p.1) (v p.1 p.2) := by
    linarith [le_abs_self (h z (u p.1) (v p.1 p.2))]
  rw [(term_sum hz hu p).tsum_prod]
  simp_rw [inner_series hz hu p]
  rw [tsum_mul_left, cb_generate hh, ker, S_factor hz hu hb,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp

/-- Two-angle period formula, including the value at the origin. -/
theorem average_formula {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) :
    F z / W z = (∫ p, ker z p ∂tor) / area := by
  have he := exchange hz hu
  simp_rw [integrand_sum hz hu] at he
  rw [integral_const_mul] at he
  have hw : 0 < W z := by unfold W; positivity
  have ha : 0 < area := by unfold area; positivity
  apply (div_eq_div_iff hw.ne' ha.ne').mpr
  apply mul_left_cancel₀ (show 1-z ≠ 0 by linarith)
  linear_combination -he

end
end SunAverage

-- ECert
-- Polynomial certificate for the two angular divergences, in ordinary z derivatives.
namespace SunAverage
noncomputable section
def D (z : ℝ) := 1+2*z-23*z^2-76*z^3-64*z^4
def B (z : ℝ) := 2*z-31*z^2-196*z^3-252*z^4
def thD (z : ℝ) := 2*z-46*z^2-228*z^3-256*z^4
def th2D (z : ℝ) := 2*z-92*z^2-684*z^3-1024*z^4
def thB (z : ℝ) := 2*z-62*z^2-588*z^3-1008*z^4
def A0 (z U : ℝ) := (1-z)*W z^2 + z^2*(1+z)*U
def A1 (z U : ℝ) := 3-12*z^2+(2*z+3*z^2)*U
def A2 (z U : ℝ) := -24*z+(2+6*z)*U
def A3 (U : ℝ) := -24+6*U
def S1 (z U V : ℝ) := 2*A0 z U*A1 z U-(8*z+72*z^2+192*z^3+160*z^4)*(U+V)
def S2 (z U V : ℝ) := 2*(A1 z U)^2+2*A0 z U*A2 z U-(8+144*z+576*z^2+640*z^3)*(U+V)
def S3 (z U V : ℝ) := 6*A1 z U*A2 z U+2*A0 z U*A3 U-(144+1152*z+1920*z^2)*(U+V)
def Su (z U : ℝ) := 2*A0 z U*z^2*(1+z)-4*z^2*W z^3
def Sv (z : ℝ) := -4*z^2*W z^3
def Y1 (w s r : ℝ) := 4*s-w*r
def Y2 (w s r t : ℝ) := 3*w*r^2-2*w*s*t-8*s*r
def Y3 (w s r t q : ℝ) := -15*w*r^3+18*w*s*r*t-4*w*s^2*q+36*s*r^2-24*s^2*t
def lhs (z s r t q : ℝ) :=
  let y1 := Y1 (W z) s r
  let y2 := Y2 (W z) s r t
  let y3 := Y3 (W z) s r t q
  let d1 := 4*s^2*z*y1
  let d2 := d1+2*s*z^2*y2
  let d3 := d1+6*s*z^2*y2+z^3*y3
  2*D z*d3 + 3*thD z*d2 + (th2D z+2*B z)*d1+8*thB z*s^3*W z
def c000 (z : ℝ) := z^2*(z-1)^1*(z+1)^0*(W z)^6*(16 + z*(188 + z*(1404 + z*(4540 + z*(8036 + z*(7704 + z*(3616 + z*(416))))))))
def c010 (z : ℝ) := z^4*(z-1)^0*(z+1)^0*(W z)^4*(16 + z*(-172 + z*(-1768 + z*(-4304 + z*(-6432 + z*(5884 + z*(17368 + z*(9856 + z*(-864)))))))))
def c020 (z : ℝ) := z^6*(z-1)^0*(z+1)^0*(W z)^2*(16 + z*(316 + z*(1520 + z*(2848 + z*(2072 + z*(-764 + z*(-3032 + z*(-1152 + z*(480)))))))))
def c030 (z : ℝ) := z^8*(z-1)^0*(z+1)^1*(W z)^0*(-16 + z*(-84 + z*(-116 + z*(100 + z*(460 + z*(616 + z*(416 + z*(-32))))))))
def c001 (z : ℝ) := z^4*(z-1)^0*(z+1)^0*(W z)^5*(-176 + z*(-1596 + z*(-4104 + z*(-5300 + z*(120 + z*(5712 + z*(3808 + z*(-192))))))))
def c011 (z : ℝ) := z^6*(z-1)^0*(z+1)^0*(W z)^3*(112 + z*(776 + z*(1776 + z*(1784 + z*(4128 + z*(5696 + z*(3392 + z*(384))))))))
def c021 (z : ℝ) := z^9*(z-1)^0*(z+1)^1*(W z)^1*(-12 + z*(36 + z*(-168 + z*(-816 + z*(-864 + z*(-192))))))
def c100 (z : ℝ) := z^2*(z-1)^1*(z+1)^0*(W z)^5*(64 + z*(448 + z*(640 + z*(-1936 + z*(-11632 + z*(-21184 + z*(-23424 + z*(-15360 + z*(-5376)))))))))
def c110 (z : ℝ) := z^4*(z-1)^0*(z+1)^0*(W z)^3*(-208 + z*(-2580 + z*(-12840 + z*(-32524 + z*(-44904 + z*(-37056 + z*(-34048 + z*(-29568 + z*(-4224 + z*(8448))))))))))
def c120 (z : ℝ) := z^6*(z-1)^0*(z+1)^0*(W z)^1*(272 + z*(2744 + z*(11056 + z*(24056 + z*(32032 + z*(38000 + z*(50816 + z*(46464 + z*(16896 + z*(-768))))))))))
def c130 (z : ℝ) := z^9*(z-1)^0*(z+1)^1*(W z)^1*(-36 + z*(108 + z*(-504 + z*(-2448 + z*(-2592 + z*(-576))))))
def c101 (z : ℝ) := z^4*(z-1)^0*(z+1)^0*(W z)^4*(-128 + z*(-1024 + z*(-3072 + z*(-3712 + z*(-3968 + z*(-8064 + z*(-12288 + z*(-6144))))))))
def P0 (z U V : ℝ) := c000 z + c010 z*U^1 + c020 z*U^2 + c030 z*U^3 + c001 z*V + c011 z*U^1*V + c021 z*U^2*V
def Pu0 (z U V : ℝ) := c010 z + c020 z*2*U^1 + c030 z*3*U^2 + c011 z*V + c021 z*2*U^1*V
def Pv0 (z U _V : ℝ) := c001 z + c011 z*U^1 + c021 z*U^2
def P1 (z U V : ℝ) := c100 z + c110 z*U^1 + c120 z*U^2 + c130 z*U^3 + c101 z*V
def Pu1 (z U _V : ℝ) := c110 z + c120 z*2*U^1 + c130 z*3*U^2
def Pv1 (z _U _V : ℝ) := c101 z

def rhs0 (z U V : ℝ) :=
  2*S z U V*((4-U)*(2*U*Pu0 z U V+V*Pv0 z U V)+(4-2*U)*P0 z U V) -
    5*P0 z U V*(4-U)*(2*U*Su z U + V*Sv z)
def rhs1 (z U V : ℝ) :=
  2*S z U V*((4*U-V^2)*Pv1 z U V - V*P1 z U V) -
    5*P1 z U V*(4*U-V^2)*Sv z
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem certE (z U V : ℝ) :
    lhs z (S z U V) (S1 z U V) (S2 z U V) (S3 z U V) =
      2*(rhs0 z U V + rhs1 z U V) := by
  unfold lhs rhs0 rhs1 Y1 Y2 Y3 S1 S2 S3 Su Sv S A0 A1 A2 A3 D B thD th2D thB
    P0 P1 Pu0 Pv0 Pv1 c000 c010 c020 c030 c001 c011 c021 c100 c110 c120 c130 c101 W
  ring
end
end SunAverage

-- Jets
namespace SunAverage
noncomputable section
open scoped Real

theorem dw (z : ℝ) : HasDerivAt W 2 z := by
  convert! (((hasDerivAt_id' z).const_mul 2).const_add 1) using 1; first | rfl | norm_num

theorem da0 (z U : ℝ) : HasDerivAt (fun z => A0 z U) (A1 z U) z := by
  have h := hasDerivAt_id' z
  convert! (((h.const_sub 1).mul ((dw z).pow 2)).add
    (((h.pow 2).mul (h.const_add 1)).mul_const U)) using 1; try rfl
  unfold A1 W; simp only [Pi.pow_apply]; ring
theorem da1 (z U : ℝ) : HasDerivAt (fun z => A1 z U) (A2 z U) z := by
  have h := hasDerivAt_id' z
  convert! (((h.pow 2).const_mul 12).const_sub 3).add
    (((h.const_mul 2).add ((h.pow 2).const_mul 3)).mul_const U) using 1; try rfl
  unfold A2; ring

theorem ds0 (z U V : ℝ) : HasDerivAt (fun z => S z U V) (S1 z U V) z := by
  have h := hasDerivAt_id' z
  convert! ((da0 z U).pow 2).sub
    ((((h.pow 2).const_mul 4).mul ((dw z).pow 3)).mul_const (U+V)) using 1; try rfl
  unfold S1 W; simp only [Pi.pow_apply]; ring
theorem ds1 (z U V : ℝ) : HasDerivAt (fun z => S1 z U V) (S2 z U V) z := by
  have h := hasDerivAt_id' z
  convert! (((da0 z U).const_mul 2).mul (da1 z U)).sub
    (((((h.const_mul 8).add ((h.pow 2).const_mul 72)).add
      ((h.pow 3).const_mul 192)).add ((h.pow 4).const_mul 160)).mul_const (U+V)) using 1; try rfl
  unfold S2; ring
theorem ds2 (z U V : ℝ) : HasDerivAt (fun z => S2 z U V) (S3 z U V) z := by
  have h := hasDerivAt_id' z
  have ha : HasDerivAt (fun z => A2 z U) (A3 U) z := by
    convert! (h.const_mul (-24)).add (((h.const_mul 6).const_add 2).mul_const U) using 1; try rfl
    unfold A3; ring
  convert! ((((da1 z U).pow 2).const_mul 2).add (((da0 z U).const_mul 2).mul ha)).sub
    (((((h.const_mul 144).const_add 8).add ((h.pow 2).const_mul 576)).add
      ((h.pow 3).const_mul 640)).mul_const (U+V)) using 1; try rfl
  unfold S3; ring

def k1 (z U V : ℝ) := Y1 (W z) (S z U V) (S1 z U V) / (2*√(S z U V)^3)
def k2 (z U V : ℝ) := Y2 (W z) (S z U V) (S1 z U V) (S2 z U V) / (4*√(S z U V)^5)
def k3 (z U V : ℝ) := Y3 (W z) (S z U V) (S1 z U V) (S2 z U V) (S3 z U V) / (8*√(S z U V)^7)

theorem dk0 {z U V : ℝ} (hh : 0 < S z U V) :
    HasDerivAt (fun z => W z / √(S z U V)) (k1 z U V) z := by
  convert! (dw z).div ((ds0 z U V).sqrt hh.ne') (by positivity) using 1; try rfl
  unfold k1 Y1
  field_simp
  nlinarith [Real.sq_sqrt hh.le]

theorem dk1 {z U V : ℝ} (hh : 0 < S z U V) :
    HasDerivAt (fun z => k1 z U V) (k2 z U V) z := by
  have h := ds0 z U V
  convert! ((h.const_mul 4).sub ((dw z).mul (ds1 z U V))).div
    (((h.sqrt hh.ne').pow 3).const_mul 2) (by change (2:ℝ)*√(S z U V)^3 ≠ 0; positivity) using 1; try rfl
  unfold k2 Y2
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  have h4 : √(S z U V)^4 = (S z U V)^2 := by
    rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hh.le]
  have h6 : √(S z U V)^6 = (S z U V)^3 := by
    rw [show 6 = 2*3 by norm_num, pow_mul, Real.sq_sqrt hh.le]
  ring_nf
  simp only [Real.sq_sqrt hh.le, h4]
  ring

theorem dk2 {z U V : ℝ} (hh : 0 < S z U V) :
    HasDerivAt (fun z => k2 z U V) (k3 z U V) z := by
  have h := ds0 z U V
  have t := ds1 z U V
  have w := dw z
  convert! ((((w.const_mul 3).mul (t.pow 2)).sub
    (((w.const_mul 2).mul h).mul (ds2 z U V))).sub ((h.const_mul 8).mul t)).div
    (((h.sqrt hh.ne').pow 5).const_mul 4) (by change (4:ℝ)*√(S z U V)^5 ≠ 0; positivity) using 1; try rfl
  unfold k3 Y3
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  have h4 : √(S z U V)^4 = (S z U V)^2 := by
    rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hh.le]
  have h6 : √(S z U V)^6 = (S z U V)^3 := by
    rw [show 6 = 2*3 by norm_num, pow_mul, Real.sq_sqrt hh.le]
  ring_nf
  simp only [h4, h6]
  ring
end
end SunAverage

-- Differentiate
namespace SunAverage
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

def box := Set.Icc (0:ℝ) (2*Real.pi) ×ˢ Set.Icc (0:ℝ) (2*Real.pi)
theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
theorem ae_box : ∀ᵐ p ∂tor, p ∈ box := by
  rw [tor, arc, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩

theorem int_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f tor := by
  obtain ⟨C,hC⟩ := box_compact.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_box.mono hC)

def valid (z : ℝ) := 0 < z ∧ z < 1/8
def regular (f : ℝ → ℝ × ℝ → ℝ) :=
  ∀ z, valid z → ∀ p : ℝ × ℝ, ContinuousAt (fun w : ℝ × ℝ × ℝ => f w.1 w.2) (z,p)

theorem regular_slice {f : ℝ → ℝ × ℝ → ℝ} (hf : regular f) {z : ℝ} (hz : valid z) :
    Continuous (f z) :=
  continuous_iff_continuousAt.mpr fun p =>
    (hf z hz p).comp (continuousAt_const.prodMk_nhds continuousAt_id)

def av (f : ℝ → ℝ × ℝ → ℝ) (z : ℝ) := (∫ p, f z p ∂tor) / area

theorem moveD {f g : ℝ → ℝ × ℝ → ℝ} (hf : regular f) (hg : regular g)
    (hd : ∀ z, valid z → ∀ p, HasDerivAt (fun y => f y p) (g z p) z)
    {z : ℝ} (hz : valid z) : HasDerivAt (av f) (av g z) z := by
  let I := Icc (z/2) ((z+1/8)/2)
  have hn : I ∈ 𝓝 z := Icc_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  have hi : ∀ y ∈ I, valid y := fun y hy =>
    ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
  have hh : ContinuousOn (fun w : ℝ × ℝ × ℝ => g w.1 w.2) (I ×ˢ box) :=
    fun w hw => (hg w.1 (hi _ hw.1) w.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod box_compact).exists_bound_of_continuousOn hh
  have hF : ∀ᶠ t in 𝓝 z, AEStronglyMeasurable (f t) tor :=
    Filter.eventually_of_mem hn fun t ht => (regular_slice hf (hi t ht)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => C) hn hF (int_cont (regular_slice hf hz))
    (regular_slice hg hz).aestronglyMeasurable
    (ae_box.mono fun p hp y hy => hC (y,p) ⟨hy,hp⟩) (integrable_const C)
    (Eventually.of_forall fun p y hy => hd y (hi y hy) p)).2.div_const area

def ker1 (z : ℝ) (p : ℝ × ℝ) := k1 z (u p.1) (v p.1 p.2)
def ker2 (z : ℝ) (p : ℝ × ℝ) := k2 z (u p.1) (v p.1 p.2)
def ker3 (z : ℝ) (p : ℝ × ℝ) := k3 z (u p.1) (v p.1 p.2)

theorem cs : Continuous (fun w : ℝ × ℝ × ℝ => S w.1 (u w.2.1) (v w.2.1 w.2.2)) := by
  unfold S W u v; fun_prop
theorem reg0 : regular ker := by
  intro z hz p
  exact (show Continuous (fun w : ℝ × ℝ × ℝ => W w.1) by unfold W; fun_prop).continuousAt.div
    cs.sqrt.continuousAt (Real.sqrt_pos.mpr (S_pos hz.1.le hz.2.le p)).ne'
theorem reg1 : regular ker1 := by
  intro z hz p
  unfold ker1 k1
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    simp only [Y1, S1, A0, A1, S, W, u, v]
    fun_prop
  · exact continuousAt_const.mul (cs.sqrt.continuousAt.pow _)
  · dsimp only
    have hp := S_pos hz.1.le hz.2.le p
    positivity
theorem reg2 : regular ker2 := by
  intro z hz p
  unfold ker2 k2
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    simp only [Y2, S2, S1, A0, A1, A2, S, W, u, v]
    fun_prop
  · exact continuousAt_const.mul (cs.sqrt.continuousAt.pow _)
  · dsimp only
    have hp := S_pos hz.1.le hz.2.le p
    positivity
theorem reg3 : regular ker3 := by
  intro z hz p
  unfold ker3 k3
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    simp only [Y3, S3, S2, S1, A0, A1, A2, A3, S, W, u, v]
    fun_prop
  · exact continuousAt_const.mul (cs.sqrt.continuousAt.pow _)
  · dsimp only
    have hp := S_pos hz.1.le hz.2.le p
    positivity
theorem av_d1 {z : ℝ} (hz : valid z) : HasDerivAt (av ker) (av ker1 z) z :=
  moveD reg0 reg1 (fun _ hx p => dk0 (S_pos hx.1.le hx.2.le p)) hz
theorem av_d2 {z : ℝ} (hz : valid z) : HasDerivAt (av ker1) (av ker2 z) z :=
  moveD reg1 reg2 (fun _ hx p => dk1 (S_pos hx.1.le hx.2.le p)) hz
theorem av_d3 {z : ℝ} (hz : valid z) : HasDerivAt (av ker2) (av ker3 z) z :=
  moveD reg2 reg3 (fun _ hx p => dk2 (S_pos hx.1.le hx.2.le p)) hz
end
end SunAverage

-- Flux
namespace SunAverage
open MeasureTheory Set
open scoped Real
noncomputable section

theorem deriv_P0 {x r t : ℝ} {a b : ℝ → ℝ} (z : ℝ)
    (ha : HasDerivAt a r x) (hb : HasDerivAt b t x) :
    HasDerivAt (fun y => P0 z (a y) (b y))
      (Pu0 z (a x) (b x)*r + Pv0 z (a x) (b x)*t) x := by
  convert! (((((((ha.pow 1).const_mul (c010 z)).const_add (c000 z)).add
    ((ha.pow 2).const_mul (c020 z))).add ((ha.pow 3).const_mul (c030 z))).add
    (hb.const_mul (c001 z))).add (((ha.pow 1).const_mul (c011 z)).mul hb)).add
    (((ha.pow 2).const_mul (c021 z)).mul hb) using 1; try rfl
  unfold Pu0 Pv0
  simp only [Pi.pow_apply]
  ring

theorem deriv_P1 {x t : ℝ} {b : ℝ → ℝ} (z U : ℝ)
    (hb : HasDerivAt b t x) :
    HasDerivAt (fun y => P1 z U (b y)) (Pv1 z U (b x)*t) x :=
  (hb.const_mul (c101 z)).const_add (c100 z+c110 z*U^1+c120 z*U^2+c130 z*U^3)

theorem deriv_S {x r t : ℝ} {a b : ℝ → ℝ} (z : ℝ)
    (ha : HasDerivAt a r x) (hb : HasDerivAt b t x) :
    HasDerivAt (fun y => S z (a y) (b y))
      (Su z (a x)*r + Sv z*t) x := by
  convert! ((((ha.const_mul (z^2*(1+z))).const_add ((1-z)*W z^2)).pow 2).sub
    ((ha.add hb).const_mul (4*z^2*W z^3))) using 1; try rfl
  unfold Su Sv A0
  ring

theorem deriv_flux {x r t : ℝ} {a b : ℝ → ℝ}
    (ha : HasDerivAt a r x) (hb : HasDerivAt b t x) (hp : 0 < b x) :
    HasDerivAt (fun y => a y / √(b y)^5)
      ((2*b x*r - 5*a x*t)/(2*√(b x)^7)) x := by
  convert! ha.div ((hb.sqrt hp.ne').pow 5)
    (by change √(b x)^5 ≠ 0; positivity) using 1; try rfl
  simp only [Pi.pow_apply]
  field_simp
  have h4 : √(b x)^4 = (b x)^2 := by
    rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hp.le]
  have h6 : √(b x)^6 = (b x)^3 := by
    rw [show 6 = 2*3 by norm_num, pow_mul, Real.sq_sqrt hp.le]
  ring_nf
  simp only [h4, h6]
  ring

def m0 (a : ℝ) := -4 * Real.cos a * Real.sin a
def m1 (a b : ℝ) := -4 * Real.cos a * Real.sin b
def fl0 (z a b : ℝ) := m0 a * P0 z (u a) (v a b) / √(S z (u a) (v a b))^5
def fl1 (z a b : ℝ) := m1 a b * P1 z (u a) (v a b) / √(S z (u a) (v a b))^5
def rhs (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) :=
  f z (u p.1) (v p.1 p.2) / (2*√(S z (u p.1) (v p.1 p.2))^7)

theorem flux0 {z : ℝ} (hz : valid z) (a b : ℝ) :
    HasDerivAt (fun x => fl0 z x b) (rhs rhs0 z (a,b)) a := by
  let r := -8*Real.cos a*Real.sin a
  let t := -4*Real.sin a*Real.cos b
  have ha : HasDerivAt u r a := by
    convert! ((Real.hasDerivAt_cos a).pow 2).const_mul 4 using 1; try rfl
    unfold r; ring
  have hb : HasDerivAt (fun y => v y b) t a := by
    convert! ((Real.hasDerivAt_cos a).const_mul 4).mul_const (Real.cos b) using 1; try rfl
    unfold t; ring
  have hm : HasDerivAt m0 (4-2*u a) a := by
    convert! ((Real.hasDerivAt_cos a).const_mul (-4)).mul (Real.hasDerivAt_sin a) using 1; try rfl
    unfold u
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hr : m0 a * r = (4-u a)*(2*u a) := by
    unfold r m0 u
    linear_combination 32 * Real.cos a ^ 2 * Real.sin_sq_add_cos_sq a
  have ht : m0 a * t = (4-u a)*v a b := by
    unfold t m0 u v
    linear_combination 16 * Real.cos a * Real.cos b * Real.sin_sq_add_cos_sq a
  convert! deriv_flux (hm.mul (deriv_P0 z ha hb)) (deriv_S z ha hb)
    (S_pos hz.1.le hz.2.le (a,b)) using 1; try rfl
  simp only [rhs, rhs0, Pi.mul_apply]
  congr 1
  linear_combination
    (5*P0 z (u a) (v a b)*Su z (u a)-2*S z (u a) (v a b)*Pu0 z (u a) (v a b))*hr +
    (5*P0 z (u a) (v a b)*Sv z-2*S z (u a) (v a b)*Pv0 z (u a) (v a b))*ht

theorem flux1 {z : ℝ} (hz : valid z) (a b : ℝ) :
    HasDerivAt (fl1 z a) (rhs rhs1 z (a,b)) b := by
  have hb : HasDerivAt (v a) (m1 a b) b := by
    convert! (Real.hasDerivAt_cos b).const_mul (4*Real.cos a) using 1; try rfl
    unfold m1; ring
  have hm : HasDerivAt (m1 a) (-v a b) b := by
    convert! (Real.hasDerivAt_sin b).const_mul (-4*Real.cos a) using 1; try rfl
    unfold v; ring
  have hsq : (m1 a b)^2 = 4*u a - (v a b)^2 := by
    unfold m1 u v
    linear_combination 16*Real.cos a^2 * Real.sin_sq_add_cos_sq b
  convert! deriv_flux (hm.mul (deriv_P1 z (u a) hb))
    (deriv_S z (hasDerivAt_const b (u a)) hb) (S_pos hz.1.le hz.2.le (a,b))
    using 1; try rfl
  simp only [rhs, rhs1, Pi.mul_apply]
  congr 1
  linear_combination
    (5*P1 z (u a) (v a b)*Sv z-2*S z (u a) (v a b)*Pv1 z (u a) (v a b))*hsq

end
end SunAverage

-- ODE
namespace SunAverage
open MeasureTheory Set Filter
open scoped Real Topology
noncomputable section

theorem cont_rhs {z : ℝ} (hz : valid z) {f : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => f z (u p.1) (v p.1 p.2))) :
    Continuous (rhs f z) := by
  apply hc.div
  · unfold S u v; fun_prop
  intro p
  have h := S_pos hz.1.le hz.2.le p
  change (2:ℝ)*√(S z (u p.1) (v p.1 p.2))^7 ≠ 0
  positivity

theorem vanish0 {z : ℝ} (hz : valid z) : (∫ p, rhs rhs0 z p ∂tor) = 0 := by
  have hc : Continuous (rhs rhs0 z) := by
    apply cont_rhs hz
    unfold rhs0 S Pu0 Pv0 P0 Su Sv A0 u v
    fun_prop
  rw [tor, integral_prod_symm _ (int_cont hc)]
  have he (b : ℝ) : (∫ a, rhs rhs0 z (a,b) ∂arc) = 0 := by
    rw [arc, ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    have ht := (hc.comp (continuous_id.prodMk (continuous_const (y := b)))).intervalIntegrable
      (0:ℝ) (2*Real.pi) (μ := volume)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a => fl0 z a b) (f' := fun a => rhs rhs0 z (a,b)) (fun a _ => flux0 hz a b) ht]
    simp [fl0, m0]
  simp_rw [he]
  simp

theorem vanish1 {z : ℝ} (hz : valid z) : (∫ p, rhs rhs1 z p ∂tor) = 0 := by
  have hc : Continuous (rhs rhs1 z) := by
    apply cont_rhs hz
    unfold rhs1 S Pv1 P1 Sv u v
    fun_prop
  rw [tor, integral_prod _ (int_cont hc)]
  have he (a : ℝ) : (∫ b, rhs rhs1 z (a,b) ∂arc) = 0 := by
    rw [arc, ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    have ht := (hc.comp ((continuous_const (y := a)).prodMk continuous_id)).intervalIntegrable
      (0:ℝ) (2*Real.pi) (μ := volume)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fl1 z a) (f' := fun b => rhs rhs1 z (a,b)) (fun b _ => flux1 hz a b) ht]
    simp [fl1, m1]
  simp_rw [he]
  simp

def op (z f g h i : ℝ) := (thB z/2)*f +
  (z*(D z+3/2*thD z+th2D z/2+B z))*g + (z^2*(3*D z+3/2*thD z))*h + (z^3*D z)*i

set_option maxHeartbeats 1200000 in
theorem op_point {z : ℝ} (hz : valid z) (p : ℝ × ℝ) :
    op z (ker z p) (ker1 z p) (ker2 z p) (ker3 z p) =
      (rhs rhs0 z p + rhs rhs1 z p) / 4 := by
  have hs := S_pos hz.1.le hz.2.le p
  have hc := certE z (u p.1) (v p.1 p.2)
  unfold lhs at hc
  dsimp only at hc
  have hs2 := Real.sq_sqrt hs.le
  let s := S z (u p.1) (v p.1 p.2)
  have h4 : √s^4 = s^2 := by rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hs.le]
  have h6 : √s^6 = s^3 := by rw [show 6 = 2*3 by norm_num, pow_mul, Real.sq_sqrt hs.le]
  unfold op ker ker1 ker2 ker3 k1 k2 k3 rhs
  field_simp
  simp only [hs2]
  linarith only [hc]

theorem op_av {z : ℝ} (hz : valid z) :
    op z (av ker z) (av ker1 z) (av ker2 z) (av ker3 z) = 0 := by
  have hi0 : Integrable (rhs rhs0 z) tor := by
    apply int_cont; apply cont_rhs hz; unfold rhs0 S Pu0 Pv0 P0 Su Sv A0 u v; fun_prop
  have hi1 : Integrable (rhs rhs1 z) tor := by
    apply int_cont; apply cont_rhs hz; unfold rhs1 S Pv1 P1 Sv u v; fun_prop
  have he : (∫ p, op z (ker z p) (ker1 z p) (ker2 z p) (ker3 z p) ∂tor) = 0 := by
    simp_rw [op_point hz]
    rw [integral_div, integral_add hi0 hi1, vanish0 hz, vanish1 hz]; norm_num
  have ha := (int_cont (regular_slice reg0 hz)).const_mul (thB z/2)
  have hb := (int_cont (regular_slice reg1 hz)).const_mul (z*(D z+3/2*thD z+th2D z/2+B z))
  have hc := (int_cont (regular_slice reg2 hz)).const_mul (z^2*(3*D z+3/2*thD z))
  have hd := (int_cont (regular_slice reg3 hz)).const_mul (z^3*D z)
  unfold op at he
  erw [integral_add ((ha.add hb).add hc) hd, integral_add (ha.add hb) hc, integral_add ha hb] at he
  simp only [integral_const_mul] at he
  unfold op av
  simp only [← mul_div_assoc, ← add_div, he, zero_div]

theorem analytic_ode {z : ℝ} (hz : valid z) :
    ∃ f₁ f₂ f₃ : ℝ → ℝ,
      (∀ t, valid t → HasDerivAt (fun t => F t / W t) (f₁ t) t ∧
        HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t) ∧
      op z (F z / W z) (f₁ z) (f₂ z) (f₃ z) = 0 := by
  refine ⟨av ker1, av ker2, av ker3, ?_, ?_⟩
  · intro t ht
    refine ⟨(av_d1 ht).congr_of_eventuallyEq ?_, av_d2 ht, av_d3 ht⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using average_formula hy.1.le hy.2.le
  · rw [average_formula hz.1.le hz.2.le]
    exact op_av hz

end
end SunAverage

-- MCert
-- Compact quotient certificate for the two roots of the tripling relation.
namespace SunTrip
noncomputable section
def sigma (t : ℝ) := t^3-2*t-3
def rel (t x : ℝ) := x^2-sigma t*x+t^4
def G (t : ℝ) := t^3+t^2-4
def Z (t : ℝ) := 4*(t^10+2*t^9-3*t^8-13*t^7-14*t^6-7*t^5+42*t^4+40*t^3-26*t^2-4*t+2)
def R (x : ℝ) := (x+4)*(x^3-2*x^2-15*x-16)
def V (x : ℝ) := x^8+4*x^7+22*x^6+228*x^5+1345*x^4+3888*x^3+6624*x^2+7376*x+3840
def gap (t x : ℝ) := sigma t-2*x
def U (t x : ℝ) := 4*t^3-(3*t^2-2)*x
def T (t x : ℝ) := (12*t^2-6*t*x)*gap t x-(3*t^2-2)*U t x
def K (t x : ℝ) := (24*t-6*x)*(gap t x)^2-12*t*U t x*gap t x+
  (12*t^2-6*t*x)*((3*t^2-2)*gap t x-2*U t x)-(3*t^2-2)*T t x
def M (t x : ℝ) := (2*U t x*K t x-3*(T t x)^2)*(x*R x)^2+V x*(U t x)^4
def N (t x : ℝ) := (x*R x*U t x)^2
def quotient (t x : ℝ) := (t*(t*(t*(t*(t*(t*(t*(t*(15728640 + t*(t*(-7864320 + t*(-7864320 + t*(983040 + t*(1966080 + t*(983040))))))))))))))) * x^0 +
    (t*(t*(t*(t*(-47185920 + t*(t*(23592960 + t*(-7864320 + t*(27262976 + t*(9830400 + t*(-2326528 + t*(-17072128 + t*(-2043904 + t*(1810432 + t*(1888256))))))))))))))) * x^1 +
    (t*(18874368 + t*(31457280 + t*(38797312 + t*(-208338944 + t*(-48889856 + t*(92536832 + t*(44400640 + t*(12881920 + t*(-1105920 + t*(7319552 + t*(-14376960 + t*(-4374528 + t*(-385024 + t*(1695744))))))))))))))) * x^2 +
    (-4784128 + t*(57540608 + t*(65765376 + t*(132382720 + t*(-329486336 + t*(-123715584 + t*(107702272 + t*(118710272 + t*(-1101824 + t*(-21987328 + t*(5481984 + t*(-5518336 + t*(-2880000 + t*(-1400832 + t*(995328))))))))))))))) * x^3 +
    (-16207872 + t*(73564160 + t*(31819776 + t*(185782272 + t*(-242513664 + t*(-123742720 + t*(33437440 + t*(107830784 + t*(-2031360 + t*(-20006144 + t*(2814720 + t*(664320 + t*(-1026304 + t*(-1302016 + t*(344320))))))))))))))) * x^4 +
    (-21954048 + t*(48676864 + t*(-28636160 + t*(132643328 + t*(-69100544 + t*(-54641920 + t*(-25947264 + t*(43137408 + t*(674000 + t*(-7390816 + t*(1418448 + t*(1956608 + t*(153344 + t*(-571904 + t*(58368))))))))))))))) * x^5 +
    (-14768384 + t*(15506944 + t*(-38235136 + t*(45179264 + t*(14227488 + t*(-2096480 + t*(-24264544 + t*(2823280 + t*(989104 + t*(-389840 + t*(481104 + t*(739456 + t*(248704 + t*(-105472 + t*(5632))))))))))))))) * x^6 +
    (-4524768 + t*(415488 + t*(-14217024 + t*(2147936 + t*(13453664 + t*(6930368 + t*(-5450120 + t*(-3230176 + t*(13152 + t*(306528 + t*(69512 + t*(25600 + t*(50944 + t*(-9216 + t*(1024))))))))))))))) * x^7 +
    (24352 + t*(-1191104 + t*(-288192 + t*(-2981696 + t*(1780384 + t*(1668992 + t*(782136 + t*(-615600 + t*(-119488 + t*(-74936 + t*(-27424 + t*(-29056 + t*(2560 + t*(-1536 + t*(256))))))))))))))) * x^8 +
    (371296 + t*(-244096 + t*(977856 + t*(-653216 + t*(-500768 + t*(-267456 + t*(382664 + t*(124096 + t*(16592 + t*(-39792 + t*(-10024 + t*(-2560 + t*(512 + t*(-512)))))))))))))) * x^9 +
    (61024 + t*(17728 + t*(156224 + t*(16640 + t*(-120864 + t*(-108896 + t*(5864 + t*(35872 + t*(13488 + t*(-872 + t*(-832 + t*(768 + t*(384))))))))))))) * x^10 +
    (-6144 + t*(6144 + t*(-15360 + t*(15360 + t*(5760 + t*(1152 + t*(-8448 + t*(-960 + t*(768 + t*(960)))))))))) * x^11 +
    (-1536 + t*(t*(-3840 + t*(768 + t*(2208 + t*(2112 + t*(-384 + t*(-576 + t*(-288))))))))) * x^12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem cert (t x : ℝ) : (G t)^2 * M t x - Z t * N t x = rel t x * quotient t x := by
  unfold M N quotient rel G Z K T U gap sigma R V
  ring

theorem compatible {t x y : ℝ} (ht : 2 < t) (hx : rel t x = 0) (hy : rel t y = 0) :
    M t x * N t y - M t y * N t x = 0 := by
  have hG : 0 < G t := by
    unfold G
    nlinarith [show 0 < t^3 by positivity]
  have h1 := cert t x
  have h2 := cert t y
  rw [hx, zero_mul] at h1
  rw [hy, zero_mul] at h2
  apply mul_left_cancel₀ (pow_ne_zero 2 hG.ne')
  linear_combination N t y*h1 - N t x*h2
end
end SunTrip

-- Normalize
namespace SunLimit
open Filter Set
open scoped Topology
noncomputable section

theorem step_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le,hx.2.le⟩)

theorem flat {f : ℝ → ℝ} {a : ℝ} (hd : ∀ x ≥ a, HasDerivAt f 0 x) :
    ∀ x ≥ a, f x = f a := by
  intro x hx
  rcases hx.eq_or_lt with he|hl
  · rw [he]
  obtain ⟨u, _, hu⟩ := step_mvt (f' := fun _ => 0) hl (fun y hy => hd y hy.1)
  have := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp hu
  linarith

theorem finite_limit_slope {f d : ℝ → ℝ} {s L C : ℝ}
    (hd : ∀ x ≥ s, HasDerivAt f (d x) x)
    (hf : Tendsto f atTop (𝓝 L)) (hc : Tendsto d atTop (𝓝 C)) :
    C = 0 := by
  have hm (x : ℝ) : ∃ u, x ≤ u ∧ (s ≤ x → d u = f (x+1) - f x) := by
    by_cases h : s ≤ x
    · obtain ⟨u, hu, he⟩ := step_mvt (f := f) (f' := d) (show x < x+1 by linarith)
        (fun t ht => hd t (h.trans ht.1))
      exact ⟨u, hu.1.le, fun _ => by simpa using he⟩
    · exact ⟨x, le_rfl, fun hx => (h hx).elim⟩
  choose w hw he using hm
  have hw' : Tendsto w atTop atTop := tendsto_atTop_mono hw tendsto_id
  have ht : Tendsto (fun x : ℝ => x+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => by dsimp; linarith) tendsto_id
  have h := (hf.comp ht).sub hf
  rw [sub_self] at h
  exact tendsto_nhds_unique (hc.comp hw') (h.congr' (by
    filter_upwards [eventually_ge_atTop s] with x hx using (he x hx).symm))

theorem normalize {g : ℝ → ℝ} {s c : ℝ} (hs : 0 < s)
    (hg : ∀ x ≥ s, 0 < g x) (ht : Tendsto g atTop (𝓝 1))
    (hd : ∀ x ≥ s, HasDerivAt (fun t => Real.log (3*g (3*t)/g t))
      (c*Real.sqrt (3*g x*g (3*x))) x) :
    g s = 1 := by
  have triple : Tendsto (fun x : ℝ => 3*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)
  have ht3 : Tendsto (fun x => g (3*x)) atTop (𝓝 1) := ht.comp triple
  have hlog : Tendsto (fun t => Real.log (3*g (3*t)/g t)) atTop (𝓝 (Real.log 3)) := by
    have h := ((ht3.const_mul 3).div ht (by norm_num)).log (by norm_num)
    simpa using h
  have hlim : Tendsto (fun x => c*Real.sqrt (3*g x*g (3*x))) atTop (𝓝 (c*Real.sqrt 3)) := by
    simpa using (((ht.const_mul 3).mul ht3).sqrt.const_mul c)
  have hc := finite_limit_slope hd hlog hlim
  have hc' : c = 0 := (mul_eq_zero.mp hc).resolve_right (by positivity)
  subst c
  simp only [zero_mul] at hd
  have hcst := flat hd
  have h3 : Real.log (3*g (3*s)/g s) = Real.log 3 := by
    apply tendsto_nhds_unique _ hlog
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop s] with x hx using (hcst x hx).symm)
  have he (x : ℝ) (hx : s ≤ x) : g (3*x) = g x := by
    have hpos := hg x hx
    have hpos3 := hg (3*x) (by linarith)
    have h : Real.log (3*g (3*x)/g x) = Real.log 3 := (hcst x hx).trans h3
    have heq := congrArg Real.exp h
    rw [Real.exp_log (by positivity), Real.exp_log (by norm_num)] at heq
    linarith [(div_eq_iff hpos.ne').mp heq]
  have hiter (n : ℕ) : g (3^n*s) = g s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (he _ (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num)))).trans ih
  have hpow : Tendsto (fun n : ℕ => (3:ℝ)^n*s) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num)).atTop_mul_const hs
  exact tendsto_nhds_unique tendsto_const_nhds ((ht.comp hpow).congr (fun n => hiter n))
end
end SunLimit

-- Riccati
namespace SunLimit
open Filter Set
open scoped Topology
noncomputable section

def invR (X Y L M : ℝ → ℝ) (t : ℝ) := (M t - L t) / Real.sqrt (X t * Y t)

/-- Equality of the Riccati expressions makes the normalized difference constant.
No division by M-L is involved. -/
theorem invR_derivative {X Y L M : ℝ → ℝ} {x l u v : ℝ} (hl : 0 < l)
    (hx : 0 < X x) (hy : 0 < Y x)
    (hX : HasDerivAt X (L x * X x / l) x) (hY : HasDerivAt Y (M x * Y x / l) x)
    (hL : HasDerivAt L u x) (hM : HasDerivAt M v x)
    (he : 2*l*v - M x^2 = 2*l*u - L x^2) :
    HasDerivAt (invR X Y L M) 0 x := by
  have hxy := mul_pos hx hy
  have hq := Real.sqrt_pos.mpr hxy
  convert! (hM.sub hL).div ((hX.mul hY).sqrt hxy.ne') hq.ne' using 1; try rfl
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [eq_div_iff (pow_ne_zero 2 hq.ne'), zero_mul]
  field_simp
  rw [Real.sq_sqrt hxy.le]
  linear_combination -(X x * Y x) * he

theorem from_riccati {g l X Y L M : ℝ → ℝ} {a s : ℝ} (has : a < s) (hs : 0 < s)
    (hg : ∀ x > a, 0 < g x) (ht : Tendsto g atTop (𝓝 1))
    (hdata : ∀ x > a, 0 < l x ∧ X x = l x * g x ∧ Y x = 3*l x * g (3*x) ∧
      HasDerivAt X (L x * X x / l x) x ∧ HasDerivAt Y (M x * Y x / l x) x ∧
      ∃ u v : ℝ, HasDerivAt L u x ∧ HasDerivAt M v x ∧
        2*l x*v - M x^2 = 2*l x*u - L x^2) :
    g s = 1 := by
  have hc : ∀ x ≥ s, invR X Y L M x = invR X Y L M s := by
    apply flat
    intro x hx
    obtain ⟨hl,hx',hy',hX,hY,u,v,hL,hM,he⟩ := hdata x (has.trans_le hx)
    have hp := hg x (by linarith)
    have hq := hg (3*x) (by linarith)
    apply invR_derivative hl _ _ hX hY hL hM he
    · rw [hx']; positivity
    · rw [hy']; positivity
  apply normalize (c := invR X Y L M s) hs (fun x hx => hg x (has.trans_le hx)) ht
  intro x hx
  obtain ⟨hl,hx',hy',hX,hY,_⟩ := hdata x (has.trans_le hx)
  have hp := hg x (by linarith)
  have hq := hg (3*x) (by linarith)
  have hx0 : 0 < X x := by rw [hx']; positivity
  have hy0 : 0 < Y x := by rw [hy']; positivity
  have he : (fun t => Real.log (3*g (3*t)/g t)) =ᶠ[𝓝 x]
      (fun t => Real.log (Y t / X t)) := by
    filter_upwards [Ioi_mem_nhds (has.trans_le hx)] with t ht'
    obtain ⟨hl', he1, he2, _⟩ := hdata t ht'
    rw [he1, he2, mul_right_comm 3, mul_comm (l t) (g t), mul_div_mul_right _ _ hl'.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hlog := (hY.div hX hx0.ne').log (div_pos hy0 hx0).ne'
  convert! hlog using 1; try rfl
  simp only [Pi.div_apply]
  rw [← hc x hx, invR]
  have hsqrt : Real.sqrt (X x * Y x) = l x * Real.sqrt (3*g x*g (3*x)) := by
    rw [hx',hy',show l x * g x * (3*l x*g (3*x)) = (l x)^2*(3*g x*g (3*x)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
  rw [hsqrt]
  field_simp

/-- Algebraic rescaling of P: A=a(X), B=a'(X), C=a''(X), U=δX, T=δU, K=δT. -/
theorem riccati_algebra {A B C U T K V : ℝ} (hA : 0 < A) (hU : 0 < U)
    (hp : 2*A*C-B^2+V*A^2=0) :
    2*((K*U-T*T)/U^2 - (T*B+U*U*C)/A + U^2*B^2/A^2) -
      (T/U-U*B/A)^2 = 2*K/U - 3*(T/U)^2 + V*U^2 := by
  field_simp
  linear_combination -U^4 * hp

end
end SunLimit

-- Bridge

namespace SunTrip
open Filter
open scoped Topology
noncomputable section

def potential (x : ℝ) := V x / (x*R x)^2
def schwarz (x u v w : ℝ) := 2*w/u - 3*(v/u)^2 + potential x * u^2
def speed (X U a : ℝ → ℝ) (s : ℝ) := U s / a (X s)
def ell (X U T a b : ℝ → ℝ) (s : ℝ) :=
  T s / U s - U s * b (X s) / a (X s)

/-- P on its exact open interval. b,c stand for the first two derivatives. -/
def PeriodODE (a b c : ℝ → ℝ) : Prop := ∀ x > 8,
  0 < a x ∧ HasDerivAt a (b x) x ∧ HasDerivAt b (c x) x ∧
  2*a x*c x-(b x)^2+potential x*(a x)^2 = 0

set_option maxHeartbeats 1200000 in
theorem jet_riccati {a b c X u v : ℝ → ℝ} {s l w : ℝ}
    (hp : PeriodODE a b c) (hx : 8 < X s) (hu : 0 < u s) (hl : 0 < l)
    (hd : HasDerivAt X (u s/l) s) (hu' : HasDerivAt u (v s/l) s)
    (hv' : HasDerivAt v (w/l) s) :
    HasDerivAt (speed X u a) (ell X u v a b s * speed X u a s / l) s ∧
    ∃ d, HasDerivAt (ell X u v a b) d s ∧
      2*l*d-(ell X u v a b s)^2 = schwarz (X s) (u s) (v s) w := by
  obtain ⟨ha,ha',hb',he⟩ := hp _ hx
  have h1 := ha'.comp s hd
  have h2 := hb'.comp s hd
  constructor
  · convert! hu'.div h1 ha.ne' using 1; try rfl
    simp only [ell, speed, Function.comp_apply]
    field_simp
  · refine ⟨_, (hv'.div hu' hu.ne').sub ((hu'.mul h2).div h1 ha.ne'), ?_⟩
    simp only [ell, Function.comp_apply, Pi.mul_apply]
    refine Eq.trans ?_ (SunLimit.riccati_algebra (T := v s) (K := w) ha hu he)
    field_simp
    ring

theorem Rpos {x : ℝ} (hx : 8 < x) : 0 < R x := by
  have h : 0 < x-8 := by linarith
  unfold R
  rw [show x^3-2*x^2-15*x-16 = (x-8)^3+22*(x-8)^2+145*(x-8)+248 by ring]
  exact mul_pos (by linarith) (by positivity)

theorem match_schwarz {t x : ℝ} (hx : 8 < x) (hu : U t x ≠ 0) :
    schwarz x (U t x) (T t x) (K t x) = M t x / N t x := by
  have hp := Rpos hx
  have hx0 : 0 < x := by linarith
  unfold schwarz potential M N
  field_simp

theorem schwarz_both {t x y : ℝ} (ht : 2 < t)
    (hx : rel t x = 0) (hy : rel t y = 0)
    (h1 : 8 < x) (h2 : 8 < y) (ux : 0 < U t x) (uy : 0 < -U t y) :
    schwarz y (-U t y) (T t y) (-K t y) = schwarz x (U t x) (T t x) (K t x) := by
  have hyu : U t y ≠ 0 := by linarith
  have he : schwarz y (-U t y) (T t y) (-K t y) = schwarz y (U t y) (T t y) (K t y) := by
    unfold schwarz
    rw [mul_neg, neg_div_neg_eq, div_neg, neg_sq, neg_sq]
  rw [he, match_schwarz h1 ux.ne', match_schwarz h2 hyu]
  have hxp := Rpos h1
  have hyp := Rpos h2
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  apply (div_eq_div_iff (by unfold N; positivity) (by unfold N; positivity)).mpr
  linarith [compatible ht hx hy]

def leftU (t X : ℝ → ℝ) (s : ℝ) := U (t s) (X s)
def rightU (t Y : ℝ → ℝ) (s : ℝ) := -U (t s) (Y s)
def accel (t X : ℝ → ℝ) (s : ℝ) := T (t s) (X s)

def RegularPair (t l X Y : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < l s ∧ 2 < t s ∧ 8 < X s ∧ 8 < Y s ∧
  rel (t s) (X s) = 0 ∧ rel (t s) (Y s) = 0 ∧
  0 < leftU t X s ∧ 0 < rightU t Y s ∧
  HasDerivAt X (leftU t X s / l s) s ∧ HasDerivAt Y (rightU t Y s / l s) s ∧
  HasDerivAt (leftU t X) (accel t X s/l s) s ∧
  HasDerivAt (rightU t Y) (accel t Y s/l s) s ∧
  HasDerivAt (accel t X) (K (t s) (X s)/l s) s ∧
  HasDerivAt (accel t Y) (-K (t s) (Y s)/l s) s

theorem normalize_pair {a b c X t l g : ℝ → ℝ} {r s : ℝ}
    (hrs : r < s) (hs : 0 < s) (hp : PeriodODE a b c)
    (ht : Tendsto g atTop (𝓝 1))
    (hg : ∀ x > r, g x = deriv X x / a (X x))
    (hpair : ∀ x > r, RegularPair t l X (fun z => X (3*z)) x)
    (hr : 0 ≤ r) : g s = 1 := by
  let Y (x : ℝ) := X (3*x)
  apply SunLimit.from_riccati (l := l) (X := speed X (leftU t X) a)
    (Y := speed Y (rightU t Y) a) (L := ell X (leftU t X) (accel t X) a b)
    (M := ell Y (rightU t Y) (accel t Y) a b) hrs hs _ ht
  · intro x hx
    obtain ⟨hl,hte,h1,h2,hx0,hy0,hu,hv,hX,hY,du,dv,ddx,ddy⟩ := hpair x hx
    have h3 : r < 3*x := by linarith
    obtain ⟨hd,dl,hdl,he⟩ := jet_riccati hp h1 hu hl hX du ddx
    obtain ⟨hd',dr,hdr,he'⟩ := jet_riccati (X := Y) (u := rightU t Y) (v := accel t Y) hp h2 hv hl hY dv ddy
    refine ⟨hl, ?_, ?_, hd, hd', dl, dr, hdl, hdr, ?_⟩
    · rw [hg x hx, hX.deriv, speed]
      field_simp
    · have hx3 := (hpair (3*x) h3).2.2.2.2.2.2.2.2.1
      have hh := hx3.comp x ((hasDerivAt_id' x).const_mul 3)
      have hh' := hY.unique hh
      rw [hg _ h3, hx3.deriv, speed]
      change rightU t Y x / l x = _ at hh'
      rw [div_eq_iff hl.ne'] at hh'
      rw [hh']
      unfold Y
      ring
    · rw [he, he']
      exact schwarz_both hte hx0 hy0 h1 h2 hu hv
  · intro x hx
    obtain ⟨hl,_,h1,_,_,_,hu,_,hd,_⟩ := hpair x hx
    rw [hg _ hx, hd.deriv]
    exact div_pos (div_pos hu hl) (hp _ h1).1

end
end SunTrip

-- Roots
namespace SunTrip
open Filter Set
open scoped Real Topology
noncomputable section
def third (x y : ℝ) := (x+y+3)^4 + 8*(x*y)*(x+y+3)^2 - (x*y)*(x*y-4)^2
def tau (X Y : ℝ → ℝ) (s : ℝ) := √(√(X s*Y s))

theorem roots {x y : ℝ} (hx : 8 < x) (hxy : x < y) (hm : third x y = 0) :
    2 < √(√(x*y)) ∧ x+y = sigma (√(√(x*y))) ∧ x*y = (√(√(x*y)))^4 := by
  have hp : 64 < x*y := by nlinarith
  have hr : 8 < √(x*y) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  let t := √(√(x*y))
  have ht : 2 < t := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have he : x*y = t^4 := by
    unfold t
    rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
  have he1 : (x+y+3)^2+4*(x*y) = t^2*(x*y+4) := by
    apply (sq_eq_sq₀ (by nlinarith [sq_nonneg (x+y+3)]) (by
      apply mul_nonneg (sq_nonneg t); linarith)).mp
    rw [mul_pow (t^2), ← pow_mul, show 2*2 = 4 by norm_num, ← he]
    unfold third at hm
    linear_combination hm
  have he2 : x+y+3 = t*(t^2-2) := by
    apply (sq_eq_sq₀ (by linarith) (mul_nonneg (by linarith) (by nlinarith))).mp
    rw [he] at he1
    linear_combination he1
  refine ⟨ht, ?_, he⟩
  change x+y = sigma t
  unfold sigma; linarith

theorem du_dt {t X : ℝ → ℝ} {s l : ℝ} (hl : l ≠ 0)
    (ht : HasDerivAt t (gap (t s) (X s)/l) s)
    (hx : HasDerivAt X (U (t s) (X s)/l) s) :
    HasDerivAt (leftU t X) (accel t X s/l) s ∧
    HasDerivAt (accel t X) (K (t s) (X s)/l) s := by
  have h1 : HasDerivAt (leftU t X) (accel t X s/l) s := by
    convert! ((ht.pow 3).const_mul 4).sub
      ((((ht.pow 2).const_mul 3).sub_const 2).mul hx) using 1; try rfl
    simp only [Pi.pow_apply, accel, T]
    field_simp; ring
  have hg : HasDerivAt (fun x => gap (t x) (X x))
      (((3*(t s)^2-2)*gap (t s) (X s)-2*U (t s) (X s))/l) s := by
    convert! ((((ht.pow 3).sub (ht.const_mul 2)).sub_const 3).sub
      (hx.const_mul 2)) using 1; try rfl
    field_simp; ring
  refine ⟨h1, ?_⟩
  convert! ((((ht.pow 2).const_mul 12).sub ((ht.const_mul 6).mul hx)).mul hg).sub
    ((((ht.pow 2).const_mul 3).sub_const 2).mul h1) using 1; try rfl
  simp only [K, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, leftU, accel]
  field_simp; ring

theorem regular_of_third {X Y : ℝ → ℝ} {r : ℝ}
    (h : ∀ s > r, 8 < X s ∧ X s < Y s ∧ third (X s) (Y s) = 0 ∧
       ∃ dx dy : ℝ, 0 < dx ∧ 0 < dy ∧ HasDerivAt X dx s ∧ HasDerivAt Y dy s) :
    ∃ t l : ℝ → ℝ, ∀ s > r, RegularPair t l X Y s := by
  let t := tau X Y
  let l (s : ℝ) := (Y s-X s) / deriv t s
  refine ⟨t,l,?_⟩
  intro s hs
  obtain ⟨hx,hxy,hm,dx,dy,hdx,hdy,hX,hY⟩ := h s hs
  have hy : 8 < Y s := by linarith
  have hx0 : 0 < X s := by linarith
  have hy0 : 0 < Y s := by linarith
  have ht : HasDerivAt t ((dx * Y s + X s * dy) /
      (2 * √(X s*Y s)) / (2*t s)) s := by
    exact ((hX.mul hY).sqrt (mul_pos hx0 hy0).ne').sqrt
      (Real.sqrt_pos.mpr (mul_pos hx0 hy0)).ne'
  have hh : HasDerivAt t (deriv t s) s := ht.deriv.symm ▸ ht
  have ht' : 0 < deriv t s := by rw [ht.deriv]; unfold t tau; positivity
  have hgap : 0 < Y s-X s := sub_pos.mpr hxy
  have hl : 0 < l s := div_pos hgap ht'
  have hl' : l s * deriv t s = Y s-X s := div_mul_cancel₀ _ ht'.ne'
  have hsigma : (X+Y) =ᶠ[𝓝 s] (fun z => sigma (t z)) := by
    filter_upwards [Ioi_mem_nhds hs] with z hz
    obtain ⟨h1,h2,h3,_⟩ := h z hz
    exact (roots h1 h2 h3).2.1
  have hp : (X*Y) =ᶠ[𝓝 s] (t^4) := by
    filter_upwards [Ioi_mem_nhds hs] with z hz
    obtain ⟨h1,h2,h3,_⟩ := h z hz
    exact (roots h1 h2 h3).2.2
  have hdσ : HasDerivAt (fun z => sigma (t z)) ((3*t s^2-2)*deriv t s) s := by
    convert! (((hh.pow 3).sub (hh.const_mul 2)).sub_const 3) using 1; try rfl
    ring
  have heσ := (hX.add hY).unique (hdσ.congr_of_eventuallyEq hsigma)
  have hep := (hX.mul hY).unique ((hh.pow 4).congr_of_eventuallyEq hp)
  norm_num at hep
  have hdx' : dx = U (t s) (X s) / l s := by
    apply (eq_div_iff hl.ne').mpr
    apply mul_left_cancel₀ ht'.ne'
    unfold U
    linear_combination dx * hl' + hep - X s * heσ
  have hdy' : dy = -U (t s) (Y s) / l s := by
    apply (eq_div_iff hl.ne').mpr
    apply mul_left_cancel₀ ht'.ne'
    unfold U
    linear_combination dy * hl' - hep + Y s * heσ
  have he : X s+Y s = sigma (t s) := hsigma.eq_of_nhds
  have he' : X s*Y s = t s^4 := hp.eq_of_nhds
  rw [hdx'] at hX
  rw [hdy'] at hY
  have htx : HasDerivAt t (gap (t s) (X s)/l s) s := by
    rw [show gap (t s) (X s)/l s = deriv t s by
      unfold gap; apply (div_eq_iff hl.ne').mpr; linarith]; exact hh
  have hty : HasDerivAt t (gap (t s) (Y s)/(-l s)) s := by
    rw [show gap (t s) (Y s)/(-l s) = deriv t s by
      unfold gap; apply (div_eq_iff (neg_ne_zero.mpr hl.ne')).mpr; linarith]; exact hh
  obtain ⟨hx1,hx2⟩ := du_dt hl.ne' htx hX
  obtain ⟨hy1,hy2⟩ := du_dt (neg_ne_zero.mpr hl.ne') hty
    (show HasDerivAt Y (U (t s) (Y s)/(-l s)) s by rw [div_neg, ← neg_div]; exact hY)
  refine ⟨hl, (roots hx hxy hm).1, hx, hy, ?_, ?_, ?_, ?_, hX, hY, hx1, ?_, hx2, ?_⟩
  · unfold rel; rw [← he, ← he']; ring
  · unfold rel; rw [← he, ← he']; ring
  · exact (by unfold leftU; rw [← (eq_div_iff hl.ne').mp hdx']; positivity)
  · exact (by unfold rightU; rw [← (eq_div_iff hl.ne').mp hdy']; positivity)
  · rw [div_neg] at hy1
    have hn := hy1.neg
    rw [neg_neg] at hn
    exact hn
  · rw [div_neg, ← neg_div] at hy2
    exact hy2

end
end SunTrip

section
-- Source (adapted, Apache-2.0): https://github.com/lefttosolve2/open-math-agents/blob/ed2092e6f39298af1cbd8e6102108504c6e3e8d1/proofs/mo-492147.R1.H3.lean#L3-L2634
-- Source blob 6beaf0caba6025ef63726daa24e31b7b16553f1f

-- Degree-three modular equation from the proof of mo-492147.R1.H3.

open Complex Function ModularGroup ModularForm Matrix.SpecialLinearGroup
  CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups ModularForm Manifold

namespace Mo492147R1H3Proof

noncomputable section

/-! ### Section 1: Complex level-26 eta quotient, holomorphicity, and real-axis match -/

private def scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) : ℍ :=
  ⟨(k : ℂ) * (z : ℂ), by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [Complex.mul_im] using mul_pos hk' z.im_pos⟩

@[simp]
private lemma coe_scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) :
    ((scaleH k hk z : ℍ) : ℂ) = (k : ℂ) * (z : ℂ) := rfl

private lemma scaleH_comp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (z : ℍ) :
    scaleH a ha (scaleH b hb z) = scaleH (a * b) (Nat.mul_pos ha hb) z := by
  ext
  simp [coe_scaleH, Nat.cast_mul, mul_assoc]

private def eta2 (z : ℍ) : ℂ := ModularForm.eta z ^ 2

private lemma eta2_ne_zero (z : ℍ) : eta2 z ≠ 0 :=
  pow_ne_zero 2 (ModularForm.eta_ne_zero z.2)

private def Afun (z : ℍ) : ℂ :=
  eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z) /
    (eta2 z * eta2 (scaleH 26 (by decide) z))

private lemma Afun_ne_zero (z : ℍ) : Afun z ≠ 0 :=
  div_ne_zero (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))
    (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))

private def Jfun (z : ℍ) : ℂ := Afun z - 2 + (Afun z)⁻¹

private def Ffun (z : ℍ) : ℂ :=
  let s := Jfun z + Jfun (scaleH 3 (by decide) z)
  let p := Jfun z * Jfun (scaleH 3 (by decide) z)
  (s + 3) ^ 4 + 8 * p * (s + 3) ^ 2 - p * (p - 4) ^ 2

private lemma differentiableAt_eta2_scale (k : ℕ) (hk : 0 < k) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((k : ℂ) * w) ^ 2) z := by
  have hkz : (k : ℂ) * z ∈ upperHalfPlaneSet := by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos hk' hz
  have h1 : DifferentiableAt ℂ ModularForm.eta ((k : ℂ) * z) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hkz
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (k : ℂ) * w) z :=
    differentiableAt_const _ |>.mul differentiableAt_id
  exact (h1.comp z h2).pow 2

private lemma mdifferentiable_Afun : MDiff Afun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun w =>
    ModularForm.eta (2 * w) ^ 2 * ModularForm.eta (13 * w) ^ 2 /
      (ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2)
  have hEq : upperHalfPlaneSet.EqOn (Afun ∘ ofComplex) g := by
    intro w hw
    simp [g, Afun, eta2, ofComplex_apply_of_im_pos hw, coe_scaleH]
  refine DifferentiableOn.congr (fun w hw => ?_) hEq
  refine DifferentiableAt.differentiableWithinAt ?_
  have h2 := differentiableAt_eta2_scale 2 (by decide) hw
  have h13 := differentiableAt_eta2_scale 13 (by decide) hw
  have h1 : DifferentiableAt ℂ (fun x : ℂ => ModularForm.eta x ^ 2) w :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 2
  have h26 := differentiableAt_eta2_scale 26 (by decide) hw
  have hden : ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2 ≠ 0 := by
    have h26w : (26 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 26) hw
    exact mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero hw))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero h26w))
  exact (h2.fun_mul h13).fun_div (h1.fun_mul h26) hden

private lemma mdifferentiable_Jfun : MDiff Jfun := by
  have hinv : MDiff (fun z : ℍ => (Afun z)⁻¹) := by
    have hA := mdifferentiable_Afun
    rw [UpperHalfPlane.mdifferentiable_iff] at hA ⊢
    intro z hz
    exact (hA z hz).inv (Afun_ne_zero _)
  exact (mdifferentiable_Afun.sub mdifferentiable_const).add hinv

private lemma mdifferentiable_Jfun_scale3 : MDiff (fun z : ℍ => Jfun (scaleH 3 (by decide) z)) := by
  have hJ := mdifferentiable_Jfun
  rw [UpperHalfPlane.mdifferentiable_iff] at hJ ⊢
  intro z hz
  have h3z : (3 : ℂ) * z ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz
  have hcomp : DifferentiableAt ℂ ((Jfun ∘ ofComplex) ∘ (fun w : ℂ => (3 : ℂ) * w)) z :=
    (hJ.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h3z)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)
  refine hcomp.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    have h3w : (3 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hw
    have heq : scaleH 3 (by decide) (ofComplex w) = ofComplex ((3 : ℂ) * w) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h3w]
    simp [Function.comp_def, heq]
  · have heq : scaleH 3 (by decide) (ofComplex z) = ofComplex ((3 : ℂ) * z) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos h3z]
    simp [Function.comp_def, heq]

private lemma mdifferentiable_Ffun : MDiff Ffun := by
  have h1 := mdifferentiable_Jfun
  have h3 := mdifferentiable_Jfun_scale3
  have hs : MDiff (fun z : ℍ => Jfun z + Jfun (scaleH 3 (by decide) z)) := h1.add h3
  have hp : MDiff (fun z : ℍ => Jfun z * Jfun (scaleH 3 (by decide) z)) := h1.mul h3
  have hs3 : MDiff (fun z : ℍ => Jfun z + Jfun (scaleH 3 (by decide) z) + 3) :=
    hs.add mdifferentiable_const
  have hp4 : MDiff (fun z : ℍ => Jfun z * Jfun (scaleH 3 (by decide) z) - 4) :=
    hp.sub mdifferentiable_const
  exact ((hs3.pow 4).add ((mdifferentiable_const.mul hp).mul (hs3.pow 2))).sub (hp.mul (hp4.pow 2))

/-! Infinite product formula for `Afun z` in terms of `q = cexp (2 * π * I * z)` -/

private lemma multipliable_one_add_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1 + q ^ (n + 1) := by
  apply multipliable_one_add_of_summable (f := fun n => q ^ (n + 1))
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

private lemma tprod_one_sub_sq_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) / (∏' n : ℕ, (1 - q ^ (n + 1))) =
      ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  have hm1 := ModularForm.multipliable_one_sub_pow hq
  have hm2 := ModularForm.multipliable_one_sub_pow hq2
  have hma := multipliable_one_add_pow hq
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => -q ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h
      have h2 : ‖q ^ (n + 1)‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  rw [div_eq_iff hne]
  rw [← hma.tprod_mul hm1]
  congr 1
  ext n
  ring

private lemma tprod_filter_not_dvd13 {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) / (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hma := multipliable_one_add_pow hq
  have hma13 := multipliable_one_add_pow hq13
  have hne13 : (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => (q ^ 13) ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : (q ^ 13) ^ (n + 1) = -1 := by linear_combination h
      have h2 : ‖(q ^ 13) ^ (n + 1)‖ = 1 := by rw [h1, norm_neg, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q ^ 13‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq13 (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq13)
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hmg : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) =
        fun n => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hsplit : (∏' n : ℕ, (1 + q ^ (n + 1))) =
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) *
      (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) := by
    rw [← hmf.tprod_mul hmg]
    congr 1; ext n; split_ifs <;> ring
  have h13eq : (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) =
      ∏' m : ℕ, (1 + (q ^ 13) ^ (m + 1)) := by
    let e : ℕ → ℕ := fun m => 13 * (m + 1) - 1
    have hinj : Function.Injective e := by
      intro a b hab
      dsimp [e] at hab
      omega
    have hsupp : Function.mulSupport (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) ⊆
        Set.range e := by
      intro n hn
      rw [Function.mem_mulSupport] at hn
      have hdvd : 13 ∣ n + 1 := by
        by_contra h
        simp [h] at hn
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by omega
      refine ⟨k - 1, ?_⟩
      dsimp [e]
      omega
    rw [← hinj.tprod_eq hsupp]
    congr 1; ext m
    have h1 : e m + 1 = 13 * (m + 1) := by dsimp [e]; omega
    rw [h1]
    simp [pow_mul]
  rw [div_eq_iff hne13, hsplit, h13eq]

private lemma Afun_eq_q_prod (z : ℍ) :
    let q := cexp (2 * π * I * (z : ℂ))
    Afun z = q⁻¹ * ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hq_eq : Periodic.qParam 1 (z : ℂ) = q := by
    simp [q, Periodic.qParam]
  have hq_k (k : ℕ) (hk : 0 < k) :
      Periodic.qParam 1 ((scaleH k hk z : ℍ) : ℂ) = q ^ k := by
    simp [q, Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; ring
  have hpre :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
      (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2) = q⁻¹ := by
    simp only [Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_neg, q]
    congr 1
    push_cast
    ring
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hpow2 : (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) ^ 2 =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
    rw [← hmf.tprod_pow 2]
    congr 1; ext n; split_ifs <;> ring
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hdiv1 := tprod_one_sub_sq_div hq
  have hdiv13 := tprod_one_sub_sq_div hq13
  have hdivf := tprod_filter_not_dvd13 hq
  have h13_26 : (q ^ 13) ^ 2 = q ^ 26 := by ring
  rw [h13_26] at hdiv13
  unfold Afun eta2 ModularForm.eta
  simp only [ModularForm.eta_q, hq_eq, hq_k]
  have h_rearrange :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 2) ^ (n + 1))) ^ 2 *
      (Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 13) ^ (n + 1))) ^ 2 /
      ((Periodic.qParam 24 (z : ℂ) * ∏' n, (1 - q ^ (n + 1))) ^ 2 *
        (Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) *
          ∏' n, (1 - (q ^ 26) ^ (n + 1))) ^ 2) =
      ((Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
       (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2)) *
      (((∏' n, (1 - (q ^ 2) ^ (n + 1))) / (∏' n, (1 - q ^ (n + 1)))) /
       ((∏' n, (1 - (q ^ 26) ^ (n + 1))) / (∏' n, (1 - (q ^ 13) ^ (n + 1))))) ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_rearrange, hpre, hdiv1, hdiv13, hdivf, hpow2]

private def realJ (y : ℝ) : ℝ :=
  let q := Real.exp (-2 * Real.pi * y)
  let A := Real.exp (2 * Real.pi * y) *
    ∏' n : ℕ, (if 13 ∣ n + 1 then 1 else (1 + q ^ (n + 1)) ^ 2)
  A - 2 + 1 / A

private lemma Jfun_I_mul_real {y : ℝ} (hy : 0 < y) :
    Jfun ⟨I * (y : ℂ), by simpa using hy⟩ = (realJ y : ℂ) := by
  let z : ℍ := ⟨I * (y : ℂ), by simpa using hy⟩
  have hA := Afun_eq_q_prod z
  have hq : cexp (2 * π * I * (z : ℂ)) = ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp only [z, ofReal_mul, ofReal_neg, ofReal_ofNat]
    have hI : I * I = -1 := I_mul_I
    linear_combination (2 * (π : ℂ) * (y : ℂ)) * hI
  have hqinv : (cexp (2 * π * I * (z : ℂ)))⁻¹ = ((Real.exp (2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [hq, ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 2; ring
  have hprod :
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + cexp (2 * π * I * (z : ℂ)) ^ (n + 1)) ^ 2)) =
      ((∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hq]
    have hcast : (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else
        (1 + ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n + 1)) ^ 2) =
        fun n : ℕ => Complex.ofRealHom (if 13 ∣ n + 1 then (1 : ℝ) else
          (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      ext n; split_ifs <;> simp
    rw [hcast]
    have hreal_m : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
        (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      have hqr1 : ‖Real.exp (-2 * Real.pi * y)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have hfn : (fun n : ℕ => (1 : ℝ) + if 13 ∣ n + 1 then (0 : ℝ) else
          Real.exp (-2 * Real.pi * y) ^ (n + 1)) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else 1 + Real.exp (-2 * Real.pi * y) ^ (n + 1) := by
        ext n; split_ifs <;> simp
      have h1 : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) := by
        rw [← hfn]
        refine multipliable_one_add_of_summable
          (f := fun n => if 13 ∣ n + 1 then (0 : ℝ) else Real.exp (-2 * Real.pi * y) ^ (n + 1)) ?_
        have hsum : Summable (fun n : ℕ => ‖Real.exp (-2 * Real.pi * y) ^ (n + 1)‖) := by
          simpa using (summable_nat_add_iff 1).mpr
            (summable_geometric_of_lt_one (norm_nonneg _) hqr1)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
        split_ifs
        · simp; positivity
        · exact le_rfl
      have h2 : (fun n : ℕ => (if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else
            (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2 := by
        ext n; split_ifs <;> simp
      rw [← h2]
      exact h1.pow 2
    exact (hreal_m.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm
  have hA_eq : Afun z =
      ((Real.exp (2 * Real.pi * y) *
        ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hA, hqinv, hprod, Complex.ofReal_mul]
  change Afun z - 2 + (Afun z)⁻¹ = (realJ y : ℂ)
  rw [hA_eq]
  unfold realJ
  push_cast
  simp [one_div]

/-! ### Section 2: Exact weight-1 transformation law for `eta2` on `SL(2, ℤ)` -/

private lemma coe_sl_num (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.num γ z = (γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ) := by
  simp [UpperHalfPlane.num]

private lemma coe_sl_denom (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma coe_sl_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  change (((mapGL ℝ γ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  exact congrArg₂ (· / ·) (coe_sl_num γ z) (coe_sl_denom γ z)

private def zeta12 : ℂ := cexp (π * I / 6)

private lemma zeta12_pow_12 : zeta12 ^ 12 = 1 := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have : ((12 : ℕ) : ℂ) * (↑π * I / 6) = 2 * ↑π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma zeta12_pow_9 : zeta12 ^ 9 = -I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((9 : ℕ) : ℂ) * (↑π * I / 6) = ↑π * I + ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private lemma zeta12_pow_3 : zeta12 ^ 3 = I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((3 : ℕ) : ℂ) * (↑π * I / 6) = ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_pi_div_two_mul_I]

private lemma zeta12_pow_zmod (a b : ZMod 12) :
    zeta12 ^ (a + b).val = zeta12 ^ a.val * zeta12 ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val = (a.val + b.val) % 12 := ZMod.val_add a b
  rw [hmod]
  have hdiv := Nat.div_add_mod (a.val + b.val) 12
  calc zeta12 ^ ((a.val + b.val) % 12)
      = (zeta12 ^ 12) ^ ((a.val + b.val) / 12) * zeta12 ^ ((a.val + b.val) % 12) := by
          rw [zeta12_pow_12, one_pow, one_mul]
    _ = zeta12 ^ (12 * ((a.val + b.val) / 12) + (a.val + b.val) % 12) := by
          rw [← pow_mul, ← pow_add]
    _ = zeta12 ^ (a.val + b.val) := by rw [hdiv]

private lemma zeta12_zpow_eq_zmod (n : ℤ) :
    zeta12 ^ n = zeta12 ^ ((n : ZMod 12).val) := by
  have hne : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have h12 : (zeta12 : ℂ) ^ (12 : ℤ) = 1 := by exact_mod_cast zeta12_pow_12
  have hrem : n = 12 * (n / 12) + (n % 12) := by omega
  have hnn : 0 ≤ n % 12 := Int.emod_nonneg n (by decide)
  have hval : ((n : ZMod 12).val : ℤ) = n % 12 := by
    have hlt : (n % 12).toNat < 12 := by omega
    have hcast : (n : ZMod 12) = (((n % 12).toNat : ℕ) : ZMod 12) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      exact (ZMod.intCast_mod n 12).symm
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  conv_lhs => rw [hrem]
  rw [zpow_add₀ hne, zpow_mul, h12, one_zpow, one_mul, ← hval, zpow_natCast]

private lemma eta2_slash_T : eta2 ∣[(1 : ℤ)] ModularGroup.T = zeta12 • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.T z = 1 := by
    rw [coe_sl_denom]; simp [ModularGroup.T]
  rw [hden, one_zpow, mul_one]
  unfold eta2 ModularForm.eta zeta12
  have hq1 : Periodic.qParam 1 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = Periodic.qParam 1 (z : ℂ) := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one, div_one]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hq24 : Periodic.qParam 24 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 =
      cexp (↑π * I / 6) * Periodic.qParam 24 (z : ℂ) ^ 2 := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod : (∏' n, (1 - ModularForm.eta_q n (((1 : ℝ) +ᵥ z : ℍ) : ℂ))) =
      ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) := by
    congr 1; ext n; rw [ModularForm.eta_q, ModularForm.eta_q, hq1]
  rw [mul_pow, mul_pow, hq24, hprod]
  ring

private lemma eta2_slash_S : eta2 ∣[(1 : ℤ)] ModularGroup.S = (-I) • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
    rw [coe_sl_denom]; simp [ModularGroup.S]
  rw [hden, zpow_neg_one]
  have he : ModularForm.eta (-(z : ℂ)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta z) := by
    simpa [neg_div, one_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  have hsq (w : ℂ) (hw : w ≠ 0) : Complex.sqrt w ^ 2 = w := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.log w * (2 : ℂ)⁻¹) = Complex.log w := by push_cast; ring
    rw [this, Complex.exp_log hw]
  have hsqI : Complex.sqrt I ^ 2 = I := hsq I I_ne_zero
  have hsqz : Complex.sqrt (z : ℂ) ^ 2 = (z : ℂ) := hsq (z : ℂ) z.ne_zero
  have hinvI : (I : ℂ)⁻¹ = -I := inv_I
  simp only [eta2, inv_neg]
  rw [he, mul_pow, mul_pow, inv_pow, hsqI, hsqz, hinvI]
  field_simp [z.ne_zero]

private lemma exists_eta2_multiplier (γ : SL(2, ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] γ = c • eta2 := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  refine Subgroup.closure_induction (p := fun g _ => ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] g = c • eta2)
    ?_ ?_ ?_ ?_ hmem
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨-I, neg_ne_zero.mpr I_ne_zero, eta2_slash_S⟩
    · exact ⟨zeta12, Complex.exp_ne_zero _, eta2_slash_T⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · rintro g h _ _ ⟨c₁, hc₁, hg⟩ ⟨c₂, hc₂, hh⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [SlashAction.slash_mul, hg, SL_smul_slash, hh, smul_smul]
  · rintro g _ ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 : eta2 = (eta2 ∣[(1 : ℤ)] g) ∣[(1 : ℤ)] g⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hg, SL_smul_slash] at h1
    have h2 := congr_arg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hc] using h2.symm

private def epsFun (γ : SL(2, ℤ)) : ℂ := (eta2 ∣[(1 : ℤ)] γ) UpperHalfPlane.I / eta2 UpperHalfPlane.I

private lemma eta2_slash_eq_eps (γ : SL(2, ℤ)) :
    eta2 ∣[(1 : ℤ)] γ = epsFun γ • eta2 := by
  obtain ⟨c, _, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI, hc]

private lemma eps_ne_zero (γ : SL(2, ℤ)) : epsFun γ ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI]; exact hc0

private lemma eta2_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    eta2 (γ • z) = epsFun γ * UpperHalfPlane.denom γ z * eta2 z := by
  have h := congr_fun (eta2_slash_eq_eps γ) z
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, zpow_neg_one] at h
  have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have h' := congr_arg (· * UpperHalfPlane.denom γ z) h
  field_simp [hden] at h' ⊢
  linear_combination h'

private def epsHom : SL(2, ℤ) →* ℂ where
  toFun := epsFun
  map_one' := by
    unfold epsFun
    rw [SlashAction.slash_one, div_self (eta2_ne_zero _)]
  map_mul' g h := by
    have h1 : eta2 ∣[(1 : ℤ)] (g * h) = (epsFun g * epsFun h) • eta2 := by
      rw [SlashAction.slash_mul, eta2_slash_eq_eps g, SL_smul_slash, eta2_slash_eq_eps h, smul_smul]
    have h2 := eta2_slash_eq_eps (g * h)
    have hI := congr_fun (h2.symm.trans h1) UpperHalfPlane.I
    simp only [Pi.smul_apply, smul_eq_mul] at hI
    exact mul_right_cancel₀ (eta2_ne_zero _) hI

private lemma eps_T : epsHom ModularGroup.T = zeta12 := by
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.T).symm.trans eta2_slash_T) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_S : epsHom ModularGroup.S = zeta12 ^ 9 := by
  rw [zeta12_pow_9]
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.S).symm.trans eta2_slash_S) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_inv (γ : SL(2, ℤ)) : epsHom γ⁻¹ = (epsHom γ)⁻¹ := by
  have h1 : epsHom γ * epsHom γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact eq_inv_of_mul_eq_one_right h1

private lemma eps_S_inv : epsHom (ModularGroup.S⁻¹) = zeta12 ^ 3 := by
  rw [eps_inv, eps_S, zeta12_pow_9, zeta12_pow_3]
  have : (-I) * I = 1 := by simp
  exact (eq_inv_of_mul_eq_one_right this).symm

private lemma eps_T_zpow (n : ℤ) : epsHom (ModularGroup.T ^ n) = zeta12 ^ ((n : ZMod 12).val) := by
  have h : epsHom (ModularGroup.T ^ n) = zeta12 ^ n := by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow, eps_T, zpow_natCast]
    | negSucc k =>
      rw [zpow_negSucc, eps_inv, map_pow, eps_T, zpow_negSucc]
  rw [h, zeta12_zpow_eq_zmod]

/-! Computable word evaluator for `SL(2, ℤ)` -/

private inductive Step
  | S
  | Si
  | T (n : ℤ)
  deriving DecidableEq

private abbrev Mat2Z := ℤ × ℤ × ℤ × ℤ

private def matMul (A B : Mat2Z) : Mat2Z :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def matInv (A : Mat2Z) : Mat2Z := (A.2.2.2, -A.2.1, -A.2.2.1, A.1)

private def matNeg (A : Mat2Z) : Mat2Z := (-A.1, -A.2.1, -A.2.2.1, -A.2.2.2)

private def matDet (A : Mat2Z) : ℤ := A.1 * A.2.2.2 - A.2.1 * A.2.2.1

private def stepMat : Step → Mat2Z
  | .S => (0, -1, 1, 0)
  | .Si => (0, 1, -1, 0)
  | .T n => (1, n, 0, 1)

private def wordMat : List Step → Mat2Z
  | [] => (1, 0, 0, 1)
  | s :: ws => matMul (stepMat s) (wordMat ws)

private def stepExp : Step → ZMod 12
  | .S => 9
  | .Si => 3
  | .T n => (n : ZMod 12)

private def wordExp : List Step → ZMod 12
  | [] => 0
  | s :: ws => stepExp s + wordExp ws

private def stepSL : Step → SL(2, ℤ)
  | .S => ModularGroup.S
  | .Si => ModularGroup.S⁻¹
  | .T n => ModularGroup.T ^ n

private def wordSL : List Step → SL(2, ℤ)
  | [] => 1
  | s :: ws => stepSL s * wordSL ws

private def slToMat2Z (g : SL(2, ℤ)) : Mat2Z := (g 0 0, g 0 1, g 1 0, g 1 1)

private lemma slToMat2Z_one : slToMat2Z 1 = (1, 0, 0, 1) := by
  simp [slToMat2Z]

private lemma slToMat2Z_mul (g h : SL(2, ℤ)) :
    slToMat2Z (g * h) = matMul (slToMat2Z g) (slToMat2Z h) := by
  simp [slToMat2Z, matMul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slToMat2Z_inv (g : SL(2, ℤ)) :
    slToMat2Z g⁻¹ = matInv (slToMat2Z g) := by
  have h1 : (g⁻¹ : SL(2, ℤ)).1 = Matrix.adjugate g.1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
  simp [slToMat2Z, matInv, h1, Matrix.adjugate_fin_two]

private lemma slToMat2Z_neg (g : SL(2, ℤ)) :
    slToMat2Z (-g) = matNeg (slToMat2Z g) := by
  simp [slToMat2Z, matNeg]

private lemma slToMat2Z_inj : Function.Injective slToMat2Z := by
  intro g h hEq
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [slToMat2Z]

private lemma slToMat2Z_stepSL (s : Step) : slToMat2Z (stepSL s) = stepMat s := by
  cases s with
  | S => simp [stepSL, stepMat, slToMat2Z, ModularGroup.S]
  | Si =>
    rw [stepSL, slToMat2Z_inv]
    simp [stepMat, slToMat2Z, matInv, ModularGroup.S]
  | T n =>
    simp [stepSL, stepMat, slToMat2Z, ModularGroup.coe_T_zpow]

private lemma slToMat2Z_wordSL (w : List Step) : slToMat2Z (wordSL w) = wordMat w := by
  induction w with
  | nil => exact slToMat2Z_one
  | cons s ws ih =>
    rw [wordSL, wordMat, slToMat2Z_mul, slToMat2Z_stepSL, ih]

private lemma eps_wordSL (w : List Step) : epsHom (wordSL w) = zeta12 ^ (wordExp w).val := by
  induction w with
  | nil => simp [wordSL, wordExp]
  | cons s ws ih =>
    rw [wordSL, wordExp, map_mul, ih, zeta12_pow_zmod]
    congr 1
    cases s with
    | S => rw [stepSL, stepExp, eps_S]; rfl
    | Si => rw [stepSL, stepExp, eps_S_inv]; rfl
    | T n => rw [stepSL, stepExp, eps_T_zpow]

/-! ### Section 3: `Gamma0 26`-invariance of `Afun` via 42-coset Schreier lemma -/

private lemma conj_Gamma0_26_sl (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26) (k : ℕ) (hk : k ∣ 26) :
    ∃ γk : SL(2, ℤ),
      slToMat2Z γk = (γ 0 0, (k : ℤ) * γ 0 1, γ 1 0 / (k : ℤ), γ 1 1) := by
  have hdvd26 : (26 : ℤ) ∣ γ 1 0 := by
    have h0 : (γ 1 0 : ZMod 26) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hkdvd : (k : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hk) hdvd26
  have hdet : γ 0 0 * γ 1 1 - ((k : ℤ) * γ 0 1) * (γ 1 0 / (k : ℤ)) = 1 := by
    have hmul : (k : ℤ) * (γ 1 0 / (k : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hkdvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  refine ⟨⟨!![γ 0 0, (k : ℤ) * γ 0 1; γ 1 0 / (k : ℤ), γ 1 1], ?_⟩, ?_⟩
  · simpa [Matrix.det_fin_two] using hdet
  · simp [slToMat2Z]

private lemma scaleH_smul_eq (γ γk : SL(2, ℤ)) (k : ℕ) (hk : 0 < k)
    (h00 : γk 0 0 = γ 0 0) (h01 : γk 0 1 = (k : ℤ) * γ 0 1)
    (h10 : (k : ℤ) * γk 1 0 = γ 1 0) (h11 : γk 1 1 = γ 1 1) (z : ℍ) :
    scaleH k hk (γ • z) = γk • scaleH k hk z ∧
      UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
  have h10c : (k : ℂ) * (γk 1 0 : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast h10
  have hden : UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
    rw [coe_sl_denom, coe_sl_denom, coe_scaleH, h11]
    linear_combination (z : ℂ) * h10c
  refine ⟨?_, hden⟩
  ext
  rw [coe_scaleH, coe_sl_smul, coe_sl_smul, coe_scaleH]
  have hden_eq : (γk 1 0 : ℂ) * ((k : ℂ) * (z : ℂ)) + (γk 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
    rw [h11]; linear_combination (z : ℂ) * h10c
  rw [hden_eq, ← mul_div_assoc, h00, h01]
  push_cast
  ring

private def conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) : SL(2, ℤ) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose

private lemma slToMat2Z_conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) :
    slToMat2Z (conjK k hk γ) = (γ.1 0 0, (k : ℤ) * γ.1 0 1, γ.1 1 0 / (k : ℤ), γ.1 1 1) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose_spec

private lemma conjK_one (k : ℕ) (hk : k ∣ 26) : conjK k hk 1 = 1 := by
  apply slToMat2Z_inj
  rw [slToMat2Z_conjK, slToMat2Z_one]
  simp

private lemma conjK_mul (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) (g h : Gamma0 26) :
    conjK k hk (g * h) = conjK k hk g * conjK k hk h := by
  apply slToMat2Z_inj
  rw [slToMat2Z_mul, slToMat2Z_conjK, slToMat2Z_conjK, slToMat2Z_conjK]
  have hg : (k : ℤ) ∣ g.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.2))
  have hh : (k : ℤ) ∣ h.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h.2))
  rcases hg with ⟨gc, hgc⟩
  rcases hh with ⟨hc, hhc⟩
  have hkZ : (k : ℤ) ≠ 0 := by omega
  have hm00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matMul, Prod.mk.injEq, hm00, hm01, hm10, hm11, hgc, hhc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring
  · ring
  · rw [Int.mul_ediv_cancel_left _ hkZ, Int.mul_ediv_cancel_left _ hkZ]
    have : (k : ℤ) * gc * h.1 0 0 + g.1 1 1 * ((k : ℤ) * hc) =
        (k : ℤ) * (gc * h.1 0 0 + g.1 1 1 * hc) := by ring
    rw [this, Int.mul_ediv_cancel_left _ hkZ]
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring

private def conjKHom (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : Gamma0 26 →* SL(2, ℤ) where
  toFun := conjK k hk
  map_one' := conjK_one k hk
  map_mul' := conjK_mul k hk hk0

private def chi26 : Gamma0 26 →* ℂ where
  toFun γ :=
    epsHom (conjKHom 2 (by decide) (by decide) γ) *
    epsHom (conjKHom 13 (by decide) (by decide) γ) *
    (epsHom (conjKHom 1 (by decide) (by decide) γ))⁻¹ *
    (epsHom (conjKHom 26 (by decide) (by decide) γ))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv]
    ring

private lemma Afun_smul_Gamma0_26 (γ : Gamma0 26) (z : ℍ) :
    Afun (γ.1 • z) = chi26 γ * Afun z := by
  have hstep (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) :
      eta2 (scaleH k hk0 (γ.1 • z)) =
        epsHom (conjKHom k hk hk0 γ) * UpperHalfPlane.denom γ.1 z * eta2 (scaleH k hk0 z) := by
    have hs := slToMat2Z_conjK k hk γ
    have hkdvd : (k : ℤ) ∣ γ.1 1 0 :=
      dvd_trans (Int.ofNat_dvd.mpr hk)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp γ.2))
    have h00 : (conjKHom k hk hk0 γ) 0 0 = γ.1 0 0 := by
      have := congr_arg Prod.fst hs; exact this
    have h01 : (conjKHom k hk hk0 γ) 0 1 = (k : ℤ) * γ.1 0 1 := by
      have := congr_arg (fun p => p.2.1) hs; exact this
    have h10 : (k : ℤ) * (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 := by
      have h10' : (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 / (k : ℤ) :=
        congr_arg (fun p => p.2.2.1) hs
      rw [h10', Int.mul_ediv_cancel' hkdvd]
    have h11 : (conjKHom k hk hk0 γ) 1 1 = γ.1 1 1 := by
      have := congr_arg (fun p => p.2.2.2) hs; exact this
    obtain ⟨hsmul, hden⟩ := scaleH_smul_eq γ.1 (conjKHom k hk hk0 γ) k hk0 h00 h01 h10 h11 z
    rw [hsmul, eta2_smul_eq, hden]
    rfl
  have h1 : eta2 (γ.1 • z) = epsHom (conjKHom 1 (by decide) (by decide) γ) *
      UpperHalfPlane.denom γ.1 z * eta2 z := by
    have h1' := hstep 1 (by decide) (by decide)
    have hs1 : scaleH 1 (by decide) (γ.1 • z) = γ.1 • z := by ext; simp [coe_scaleH]
    have hs1' : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
    rwa [hs1, hs1'] at h1'
  have h2 := hstep 2 (by decide) (by decide)
  have h13 := hstep 13 (by decide) (by decide)
  have h26 := hstep 26 (by decide) (by decide)
  have hden : UpperHalfPlane.denom γ.1 z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have he1 : epsHom (conjKHom 1 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  have he26 : epsHom (conjKHom 26 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  unfold Afun chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h2, h13, h1, h26]
  field_simp [hden, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]

private def kerChi26 : Subgroup SL(2, ℤ) :=
  (chi26.ker).map (Gamma0 26).subtype

private lemma mem_kerChi26_iff {γ : SL(2, ℤ)} :
    γ ∈ kerChi26 ↔ ∃ h : γ ∈ Gamma0 26, chi26 ⟨γ, h⟩ = 1 := by
  simp [kerChi26, MonoidHom.mem_ker]

private lemma neg_one_mem_kerChi26 : (-1 : SL(2, ℤ)) ∈ kerChi26 := by
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 26 := by
    rw [Gamma0_mem]; simp
  refine mem_kerChi26_iff.mpr ⟨hmem, ?_⟩
  have hck (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : conjKHom k hk hk0 ⟨-1, hmem⟩ = -1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_neg, slToMat2Z_one]
    simp [matNeg]
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hck]
  have hne : epsHom (-1 : SL(2, ℤ)) ≠ 0 := eps_ne_zero _
  field_simp [hne]

private lemma mem_kerChi26_of_words (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26)
    (w1 w2 w13 w26 : List Step)
    (h1 : wordMat w1 = (γ 0 0, γ 0 1, γ 1 0, γ 1 1))
    (h2 : wordMat w2 = (γ 0 0, 2 * γ 0 1, γ 1 0 / 2, γ 1 1))
    (h13 : wordMat w13 = (γ 0 0, 13 * γ 0 1, γ 1 0 / 13, γ 1 1))
    (h26 : wordMat w26 = (γ 0 0, 26 * γ 0 1, γ 1 0 / 26, γ 1 1))
    (hexp : wordExp w2 + wordExp w13 = wordExp w1 + wordExp w26) :
    γ ∈ kerChi26 := by
  refine mem_kerChi26_iff.mpr ⟨hγ, ?_⟩
  have hc1 : conjKHom 1 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h1]
    simp
  have hc2 : conjKHom 2 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w2 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h2]
    rfl
  have hc13 : conjKHom 13 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w13 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h13]
    rfl
  have hc26 : conjKHom 26 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w26 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h26]
    rfl
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hc1, hc2, hc13, hc26, eps_wordSL]
  have hne1 : zeta12 ^ (wordExp w1).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hne26 : zeta12 ^ (wordExp w26).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have heq : zeta12 ^ (wordExp w2).val * zeta12 ^ (wordExp w13).val =
      zeta12 ^ (wordExp w1).val * zeta12 ^ (wordExp w26).val := by
    rw [← zeta12_pow_zmod, ← zeta12_pow_zmod, hexp]
  field_simp [hne1, hne26]
  exact heq

/-! 42-coset Schreier table and 13 generators for `Gamma0 26` -/

private inductive EdgeKind
  | one
  | negOne
  | gen (k : Fin 13)
  | negGen (k : Fin 13)
  | invGen (k : Fin 13)
  | negInvGen (k : Fin 13)
  deriving DecidableEq

private def repMatData : Array Mat2Z := #[
  (1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, -1),
  (0, -1, 1, 2), (0, -1, 1, -2), (0, -1, 1, 3), (-1, 0, 2, -1),
  (0, -1, 1, -3), (-1, 0, -2, -1), (0, -1, 1, 4), (-1, 0, 3, -1),
  (-1, 1, 2, -3), (0, -1, 1, -4), (-1, 0, -3, -1), (-1, -1, -2, -3),
  (0, -1, 1, 5), (-1, 0, 4, -1), (-1, -1, 3, 2), (-1, 1, 3, -4),
  (-1, 2, 2, -5), (0, -1, 1, -5), (-1, 0, -4, -1), (-1, -1, -3, -4),
  (-1, 1, -3, 2), (-1, -2, -2, -5), (0, -1, 1, 6), (-1, 1, 4, -5),
  (-1, -2, 3, 5), (-1, 2, 3, -7), (0, -1, 1, -6), (-1, -1, -4, -5),
  (-1, -2, -3, -7), (-1, 2, -3, 5), (-1, 2, 4, -9), (-1, 3, 3, -10),
  (-1, -2, -4, -9), (-1, -3, -3, -10), (-1, 3, 4, -13), (-1, 4, 3, -13),
  (3, 1, -13, -4), (4, 1, -13, -3)
]

private def genMatData : Array Mat2Z := #[
  (-55, -13, 182, 43),
  (-49, -11, 156, 35),
  (-25, -8, -78, -25),
  (-25, -6, -104, -25),
  (-23, -5, -78, -17),
  (-23, 5, 78, -17),
  (-11, -3, 26, 7),
  (-11, 3, -26, 7),
  (-9, -1, -26, -3),
  (-9, 1, 26, -3),
  (-5, -1, 26, 5),
  (-5, 1, -26, 5),
  (-1, -1, 0, -1)
]

private def genWordsData : Array (List Step × List Step × List Step × List Step) := #[
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (4), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (10), .Si, .T (2), .S, .T (1)], [.T (-4), .Si, .T (-14), .S, .T (3)], [.T (-8), .Si, .T (-7), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-5), .Si, .T (2), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (2), .Si, .T (-2), .Si, .T (4), .Si, .T (-2), .Si], [.T (-4), .Si, .T (12), .Si, .T (3)], [.T (-8), .Si, .T (6), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (8), .Si, .T (-3), .S], [.Si, .T (-2), .Si, .T (-2), .Si, .T (4), .Si, .T (3), .Si, .T (1)], [.T (4), .Si, .T (-6), .Si, .T (4)], [.T (8), .Si, .T (-3), .Si, .T (8)]),
  ([.Si, .T (-4), .Si, .T (6), .Si, .T (-4), .S], [.Si, .T (-2), .Si, .T (12), .Si, .T (-2), .S], [.T (3), .Si, .T (-8), .Si, .T (3)], [.T (6), .Si, .T (-4), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (3), .Si, .T (2), .Si, .T (-4), .Si], [.Si, .T (-2), .Si, .T (-3), .Si, .T (4), .Si, .T (2), .Si, .T (1)], [.T (4), .Si, .T (6), .S, .T (3)], [.T (8), .Si, .T (3), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (-2), .Si, .T (4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (-4), .Si, .T (-2), .S, .T (-1)], [.T (-4), .Si, .T (-6), .S, .T (-3)], [.T (-8), .Si, .T (-3), .S, .T (-6)]),
  ([.Si, .T (2), .Si, .T (-3), .Si, .T (-4), .Si], [.Si, .T (1), .Si, .T (-6), .Si, .T (-2), .Si], [.T (-6), .Si, .T (-2), .S, .T (3)], [.T (-11), .S, .T (7)]),
  ([.Si, .T (-2), .Si, .T (3), .Si, .T (4), .Si], [.Si, .T (-1), .Si, .T (6), .Si, .T (2), .Si], [.T (6), .Si, .T (2), .S, .T (-3)], [.T (11), .Si, .T (-7)]),
  ([.Si, .T (-3), .Si, .T (-9), .Si], [.Si, .T (-1), .Si, .T (2), .Si, .T (-4), .S], [.T (4), .Si, .T (-2), .Si, .T (1)], [.T (9), .Si, .T (3)]),
  ([.Si, .T (3), .Si, .T (9), .S], [.Si, .T (1), .Si, .T (-2), .Si, .T (4), .S], [.T (-4), .Si, .T (2), .Si, .T (-1)], [.T (-9), .S, .T (-3)]),
  ([.Si, .T (5), .Si, .T (-5), .Si], [.Si, .T (3), .Si, .T (2), .Si, .T (-2), .S], [.T (-2), .Si, .T (2), .Si, .T (3)], [.T (-5), .S, .T (5)]),
  ([.Si, .T (-5), .Si, .T (5), .S], [.Si, .T (-3), .Si, .T (-2), .Si, .T (2), .S], [.T (2), .Si, .T (-2), .Si, .T (-3)], [.T (5), .Si, .T (-5)]),
  ([.S, .S, .T (1)], [.S, .S, .T (2)], [.S, .S, .T (13)], [.S, .S, .T (26)])
]

private def edgeSData : Array (Fin 42 × EdgeKind) := #[
  (1, .one), (0, .negOne), (3, .negInvGen 12), (2, .gen 12),
  (7, .one), (9, .one), (11, .one), (4, .negOne),
  (14, .one), (5, .negOne), (17, .one), (6, .negOne),
  (18, .negOne), (22, .one), (8, .negOne), (24, .one),
  (16, .gen 10), (10, .negOne), (12, .one), (20, .negInvGen 6),
  (19, .gen 6), (21, .negGen 11), (13, .negOne), (25, .invGen 7),
  (15, .negOne), (23, .negGen 7), (27, .negGen 10), (26, .negGen 10),
  (29, .negGen 6), (28, .invGen 6), (31, .negGen 11), (30, .negGen 11),
  (33, .negInvGen 7), (32, .gen 7), (37, .invGen 4), (36, .gen 5),
  (35, .negInvGen 5), (34, .negGen 4), (40, .one), (41, .one),
  (38, .negOne), (39, .negOne)
]

private def edgeTData : Array (Fin 42 × EdgeKind) := #[
  (0, .negGen 12), (2, .one), (4, .one), (1, .one),
  (6, .one), (3, .one), (10, .one), (9, .invGen 12),
  (5, .one), (15, .one), (16, .one), (18, .one),
  (7, .one), (8, .one), (23, .one), (25, .one),
  (26, .one), (20, .invGen 6), (28, .one), (11, .one),
  (12, .one), (13, .one), (31, .one), (32, .one),
  (14, .one), (22, .gen 7), (33, .invGen 8), (17, .one),
  (30, .negGen 9), (19, .one), (21, .one), (36, .one),
  (37, .one), (24, .one), (27, .one), (29, .one),
  (38, .negGen 3), (39, .negGen 2), (34, .one), (35, .one),
  (41, .invGen 0), (40, .negGen 1)
]

private def repMat (i : Fin 42) : Mat2Z := repMatData[i.val]'(by simp [repMatData])

private def genMat (k : Fin 13) : Mat2Z := genMatData[k.val]'(by simp [genMatData])

private def genWords (k : Fin 13) : List Step × List Step × List Step × List Step :=
  genWordsData[k.val]'(by simp [genWordsData])

private def edgeS (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeSData[i.val]'(by simp [edgeSData])

private def edgeT (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeTData[i.val]'(by simp [edgeTData])

private lemma repMat_det : ∀ i : Fin 42, matDet (repMat i) = 1 := by decide

private lemma genMat_det : ∀ k : Fin 13, matDet (genMat k) = 1 := by decide

private lemma genMat_c_mod : ∀ k : Fin 13, (genMat k).2.2.1 % 26 = 0 := by decide

private lemma repMat_distinct :
    ∀ i j : Fin 42, (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 → i = j := by decide

private lemma genWords_check :
    ∀ k : Fin 13,
      let g := genMat k
      let ws := genWords k
      wordMat ws.1 = g ∧
      wordMat ws.2.1 = (g.1, 2 * g.2.1, g.2.2.1 / 2, g.2.2.2) ∧
      wordMat ws.2.2.1 = (g.1, 13 * g.2.1, g.2.2.1 / 13, g.2.2.2) ∧
      wordMat ws.2.2.2 = (g.1, 26 * g.2.1, g.2.2.1 / 26, g.2.2.2) ∧
      wordExp ws.2.1 + wordExp ws.2.2.1 = wordExp ws.1 + wordExp ws.2.2.2 := by decide

private def edgeKindMat : EdgeKind → Mat2Z
  | .one => (1, 0, 0, 1)
  | .negOne => (-1, 0, 0, -1)
  | .gen k => genMat k
  | .negGen k => matNeg (genMat k)
  | .invGen k => matInv (genMat k)
  | .negInvGen k => matNeg (matInv (genMat k))

private lemma edgeS_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (0, -1, 1, 0)) (matInv (repMat (edgeS i).1)) =
        edgeKindMat (edgeS i).2 := by decide

private lemma edgeT_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (1, 1, 0, 1)) (matInv (repMat (edgeT i).1)) =
        edgeKindMat (edgeT i).2 := by decide

private def mkSL (M : Mat2Z) (hdet : matDet M = 1) : SL(2, ℤ) :=
  ⟨!![M.1, M.2.1; M.2.2.1, M.2.2.2], by simpa [Matrix.det_fin_two, matDet] using hdet⟩

private lemma slToMat2Z_mkSL (M : Mat2Z) (hdet : matDet M = 1) :
    slToMat2Z (mkSL M hdet) = M := by
  simp [slToMat2Z, mkSL]

private lemma mkSL_00 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 0 = M.1 := rfl
private lemma mkSL_01 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 1 = M.2.1 := rfl
private lemma mkSL_10 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 0 = M.2.2.1 := rfl
private lemma mkSL_11 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 1 = M.2.2.2 := rfl

private def repSL (i : Fin 42) : SL(2, ℤ) := mkSL (repMat i) (repMat_det i)

private def genSL (k : Fin 13) : SL(2, ℤ) := mkSL (genMat k) (genMat_det k)

private lemma genSL_mem_kerChi26 (k : Fin 13) : genSL k ∈ kerChi26 := by
  have hc := genWords_check k
  have hmem : genSL k ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (genMat_c_mod k)
  refine mem_kerChi26_of_words (genSL k) hmem
    (genWords k).1 (genWords k).2.1 (genWords k).2.2.1 (genWords k).2.2.2 ?_ ?_ ?_ ?_ hc.2.2.2.2
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1

private lemma edgeKind_mem_kerChi26 (g : SL(2, ℤ)) (ek : EdgeKind)
    (h : slToMat2Z g = edgeKindMat ek) : g ∈ kerChi26 := by
  cases ek with
  | one =>
    have : g = 1 := slToMat2Z_inj (by rw [h, slToMat2Z_one]; rfl)
    rw [this]; exact kerChi26.one_mem
  | negOne =>
    have : g = -1 := slToMat2Z_inj (by rw [h, slToMat2Z_neg, slToMat2Z_one]; rfl)
    rw [this]; exact neg_one_mem_kerChi26
  | gen k =>
    have : g = genSL k := slToMat2Z_inj (by rw [h, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact genSL_mem_kerChi26 k
  | negGen k =>
    have : g = (-1) * genSL k := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (genSL_mem_kerChi26 k)
  | invGen k =>
    have : g = (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.inv_mem (genSL_mem_kerChi26 k)
  | negInvGen k =>
    have : g = (-1) * (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (kerChi26.inv_mem (genSL_mem_kerChi26 k))

private lemma repSL_distinct {i j : Fin 42} (h : repSL i * (repSL j)⁻¹ ∈ Gamma0 26) : i = j := by
  have hdvd : (26 : ℤ) ∣ (repSL i * (repSL j)⁻¹) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h)
  have hmod : (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 := by
    have heq : (matMul (repMat i) (matInv (repMat j))).2.2.1 = (repSL i * (repSL j)⁻¹) 1 0 := by
      have hm : slToMat2Z (repSL i * (repSL j)⁻¹) = matMul (repMat i) (matInv (repMat j)) := by
        rw [slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
      exact (congr_arg (fun p => p.2.2.1) hm).symm
    rw [heq]
    exact Int.emod_eq_zero_of_dvd hdvd
  exact repMat_distinct i j hmod

private lemma Gamma0_26_le_kerChi26 : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 26 → γ ∈ kerChi26 := by
  let P : SL(2, ℤ) → Prop := fun g =>
    ∀ i : Fin 42, ∃ j : Fin 42, repSL i * g * (repSL j)⁻¹ ∈ kerChi26
  have hP : ∀ g : SL(2, ℤ), P g := by
    intro g
    have hmem : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hmem
    · intro x hx
      rcases hx with rfl | rfl
      · intro i
        refine ⟨(edgeS i).1, edgeKind_mem_kerChi26 _ (edgeS i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hS : slToMat2Z ModularGroup.S = (0, -1, 1, 0) := by
          simp [slToMat2Z, ModularGroup.S]
        rw [hS]
        exact edgeS_check i
      · intro i
        refine ⟨(edgeT i).1, edgeKind_mem_kerChi26 _ (edgeT i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hT : slToMat2Z ModularGroup.T = (1, 1, 0, 1) := by
          simp [slToMat2Z, ModularGroup.T]
        rw [hT]
        exact edgeT_check i
    · intro i
      exact ⟨i, by simp [kerChi26.one_mem]⟩
    · intro x y _ _ hx hy i
      obtain ⟨j, hj⟩ := hx i
      obtain ⟨k, hk⟩ := hy j
      refine ⟨k, ?_⟩
      have hmul : (repSL i * x * (repSL j)⁻¹) * (repSL j * y * (repSL k)⁻¹) =
          repSL i * (x * y) * (repSL k)⁻¹ := by group
      rw [← hmul]
      exact kerChi26.mul_mem hj hk
    · intro x _ hx
      let f : Fin 42 → Fin 42 := fun i => (hx i).choose
      have hf : ∀ i, repSL i * x * (repSL (f i))⁻¹ ∈ kerChi26 := fun i => (hx i).choose_spec
      have hinj : Function.Injective f := by
        intro a b hab
        have ha := (mem_kerChi26_iff.mp (hf a)).1
        have hb := (mem_kerChi26_iff.mp (hf b)).1
        have h1 : repSL a * (repSL b)⁻¹ =
            (repSL a * x * (repSL (f a))⁻¹) * (repSL b * x * (repSL (f b))⁻¹)⁻¹ := by
          rw [hab]; group
        exact repSL_distinct (by rw [h1]; exact (Gamma0 26).mul_mem ha ((Gamma0 26).inv_mem hb))
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      intro k
      obtain ⟨i, rfl⟩ := hsurj k
      refine ⟨i, ?_⟩
      have hinv : (repSL i * x * (repSL (f i))⁻¹)⁻¹ = repSL (f i) * x⁻¹ * (repSL i)⁻¹ := by group
      rw [← hinv]
      exact kerChi26.inv_mem (hf i)
  intro γ hγ
  obtain ⟨j, hj⟩ := hP γ 0
  have h0 : repSL 0 = 1 := slToMat2Z_inj (by rw [repSL, slToMat2Z_mkSL, slToMat2Z_one]; rfl)
  rw [h0, one_mul] at hj
  have hjG : γ * (repSL j)⁻¹ ∈ Gamma0 26 := (mem_kerChi26_iff.mp hj).1
  have hrepj : repSL j ∈ Gamma0 26 := by
    have : (repSL j)⁻¹ = γ⁻¹ * (γ * (repSL j)⁻¹) := by group
    have hinv : (repSL j)⁻¹ ∈ Gamma0 26 := by
      rw [this]; exact (Gamma0 26).mul_mem ((Gamma0 26).inv_mem hγ) hjG
    simpa using (Gamma0 26).inv_mem hinv
  have hj0 : j = 0 := by
    apply repSL_distinct
    rw [h0, inv_one, mul_one]
    exact hrepj
  subst hj0
  simpa [h0] using hj

private lemma Afun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Afun (γ • z) = Afun z := by
  have hk := Gamma0_26_le_kerChi26 γ hγ
  obtain ⟨hγ', hchi⟩ := mem_kerChi26_iff.mp hk
  have h := Afun_smul_Gamma0_26 ⟨γ, hγ'⟩ z
  rw [hchi, one_mul] at h
  exact h

private lemma Jfun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Jfun (γ • z) = Jfun z := by
  unfold Jfun
  rw [Afun_Gamma0_26_invariant hγ z]

private lemma Gamma0_78_le_Gamma0_26 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 78) : γ ∈ Gamma0 26 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by decide : (26 : ℤ) ∣ 78) hγ

private lemma Ffun_Gamma0_78_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 78) (z : ℍ) :
    Ffun (γ • z) = Ffun z := by
  have h26 : γ ∈ Gamma0 26 := Gamma0_78_le_Gamma0_26 hγ
  have hJ1 : Jfun (γ • z) = Jfun z := Jfun_Gamma0_26_invariant h26 z
  have h78dvd : (78 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have h3dvd : (3 : ℤ) ∣ γ 1 0 := dvd_trans (by decide : (3 : ℤ) ∣ 78) h78dvd
  have hdet3 : γ 0 0 * γ 1 1 - (3 * γ 0 1) * (γ 1 0 / 3) = 1 := by
    have hmul : (3 : ℤ) * (γ 1 0 / 3) = γ 1 0 := Int.mul_ediv_cancel' h3dvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  let γ3 : SL(2, ℤ) := ⟨!![γ 0 0, 3 * γ 0 1; γ 1 0 / 3, γ 1 1], by
    simpa [Matrix.det_fin_two] using hdet3⟩
  have hγ3_26 : γ3 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases h78dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    show γ 1 0 / 3 = 26 * c
    rw [hc]
    have : (78 : ℤ) * c = 3 * (26 * c) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hsmul3 : scaleH 3 (by decide) (γ • z) = γ3 • scaleH 3 (by decide) z := by
    refine (scaleH_smul_eq γ γ3 3 (by decide) rfl rfl ?_ rfl z).1
    exact Int.mul_ediv_cancel' h3dvd
  have hJ3 : Jfun (scaleH 3 (by decide) (γ • z)) = Jfun (scaleH 3 (by decide) z) := by
    rw [hsmul3, Jfun_Gamma0_26_invariant hγ3_26]
  unfold Ffun
  rw [hJ1, hJ3]

/-! ### Section 4: Atkin-Lehner involutions and 8-cusp decomposition on `Gamma0 78` -/

private def mkGLPos (a b c d : ℝ) (hdet : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
    simpa [Matrix.det_fin_two] using hdet.ne')

private lemma mkGLPos_det (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    0 < (mkGLPos a b c d hdet).det.val := by
  simpa [mkGLPos, Matrix.det_fin_two] using hdet

private lemma coe_mkGLPos_smul (a b c d : ℝ) (hdet : 0 < a * d - b * c) (z : ℍ) :
    ((mkGLPos a b c d hdet • z : ℍ) : ℂ) =
      ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (mkGLPos_det a b c d hdet)]
  simp [mkGLPos, UpperHalfPlane.num, UpperHalfPlane.denom]

private def W26 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 26 0 (by norm_num)

private lemma Afun_W26 (z : ℍ) : Afun (W26 • z) = Afun z := by
  have hW : ((W26 • z : ℍ) : ℂ) = -1 / (26 * (z : ℂ)) := by
    rw [W26, coe_mkGLPos_smul]; push_cast; ring
  have hStep (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k * m = 26) :
      scaleH k hk (W26 • z) = ModularGroup.S • scaleH m hm z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    have hkmc : (k : ℂ) * (m : ℂ) = 26 := by exact_mod_cast hkm
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hkc, hmc, z.ne_zero]
    linear_combination -(z : ℂ) * hkmc
  have h1 : W26 • z = ModularGroup.S • scaleH 26 (by decide) z := by
    have := hStep 1 26 (by decide) (by decide) rfl
    have hs : scaleH 1 (by decide) (W26 • z) = W26 • z := by ext; simp [coe_scaleH]
    rwa [hs] at this
  have h2 := hStep 2 13 (by decide) (by decide) rfl
  have h13 := hStep 13 2 (by decide) (by decide) rfl
  have h26 := hStep 26 1 (by decide) (by decide) rfl
  have hs1 : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
  rw [hs1] at h26
  have hS (w : ℍ) : eta2 (ModularGroup.S • w) = (-I) * (w : ℂ) * eta2 w := by
    rw [eta2_smul_eq, show epsFun ModularGroup.S = epsHom ModularGroup.S from rfl,
      eps_S, zeta12_pow_9, coe_sl_denom]
    simp [ModularGroup.S]
  unfold Afun
  rw [h2, h13, h26, h1, hS, hS, hS, hS]
  simp only [coe_scaleH]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp [hz, I_ne_zero, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]
  ring

private lemma Jfun_W26 (z : ℍ) : Jfun (W26 • z) = Jfun z := by
  unfold Jfun; rw [Afun_W26]

private def W2_26 : GL (Fin 2) ℝ := mkGLPos 2 (-1) 26 (-12) (by norm_num)

private lemma Afun_W2_26 (z : ℍ) : Afun (W2_26 • z) = (Afun z)⁻¹ := by
  let a1 : SL(2, ℤ) := mkSL (1, -1, 13, -12) (by decide)
  let a2 : SL(2, ℤ) := mkSL (2, -1, 13, -6) (by decide)
  let a13 : SL(2, ℤ) := mkSL (1, -13, 1, -12) (by decide)
  let a26 : SL(2, ℤ) := mkSL (2, -13, 1, -6) (by decide)
  have hw1 : a1 = wordSL [.Si, .T (-13), .S, .T (-1)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw2 : a2 = wordSL [.Si, .T (-6), .Si, .T (2), .Si] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw13 : a13 = wordSL [.T (1), .S, .T (-12)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw26 : a26 = wordSL [.T (2), .S, .T (-6)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have heps : epsHom a2 * epsHom a13 = epsHom a1 * epsHom a26 := by
    rw [hw1, hw2, hw13, hw26, eps_wordSL, eps_wordSL, eps_wordSL, eps_wordSL,
      ← zeta12_pow_zmod, ← zeta12_pow_zmod]
    congr 2
  have hW : ((W2_26 • z : ℍ) : ℂ) = (2 * (z : ℂ) - 1) / (26 * (z : ℂ) - 12) := by
    rw [W2_26, coe_mkGLPos_smul]; push_cast; ring
  have hden0 : (26 * (z : ℂ) - 12) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
    linarith [z.im_pos]
  have hden13 : (13 * (z : ℂ) - 6) ≠ 0 := by
    intro h
    have : 26 * (z : ℂ) - 12 = 2 * (13 * (z : ℂ) - 6) := by ring
    exact hden0 (by rw [this, h, mul_zero])
  have h1 : W2_26 • z = a1 • scaleH 2 (by decide) z := by
    ext
    rw [hW, coe_sl_smul, coe_scaleH]
    simp only [a1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h2 : scaleH 2 (by decide) (W2_26 • z) = a2 • z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul]
    simp only [a2, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have h13 : scaleH 13 (by decide) (W2_26 • z) = a13 • scaleH 26 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a13, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden0 using 1; ring)]
    ring
  have h26 : scaleH 26 (by decide) (W2_26 • z) = a26 • scaleH 13 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a26, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have hd1 : UpperHalfPlane.denom a1 (scaleH 2 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a1, mkSL_10, mkSL_11]; push_cast; ring
  have hd2 : UpperHalfPlane.denom a2 z = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom]; simp only [a2, mkSL_10, mkSL_11]; push_cast; ring
  have hd13 : UpperHalfPlane.denom a13 (scaleH 26 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a13, mkSL_10, mkSL_11]; push_cast; ring
  have hd26 : UpperHalfPlane.denom a26 (scaleH 13 (by decide) z) = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a26, mkSL_10, mkSL_11]; push_cast; ring
  unfold Afun
  rw [h2, h13, h26, h1, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq,
    hd1, hd2, hd13, hd26]
  have he1 : epsFun a1 ≠ 0 := eps_ne_zero a1
  have he26 : epsFun a26 ≠ 0 := eps_ne_zero a26
  have heps' : epsFun a2 * epsFun a13 = epsFun a1 * epsFun a26 := heps
  have hnum_rew :
      epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z)) =
      (epsFun a1 * epsFun a26) * ((13 * (z : ℂ) - 6) * (26 * (z : ℂ) - 12) *
        (eta2 z * eta2 (scaleH 26 (by decide) z))) := by
    rw [← heps']; ring
  have hL : (epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z))) /
      (epsFun a1 * (26 * (z : ℂ) - 12) * eta2 (scaleH 2 (by decide) z) *
        (epsFun a26 * (13 * (z : ℂ) - 6) * eta2 (scaleH 13 (by decide) z))) =
      (eta2 z * eta2 (scaleH 26 (by decide) z)) /
      (eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z)) := by
    rw [hnum_rew]
    field_simp [hden0, hden13, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 2 (by decide) z),
      eta2_ne_zero (scaleH 13 (by decide) z), eta2_ne_zero (scaleH 26 (by decide) z)]
    rw [div_self (by convert hden0 using 1; ring)]
  rw [hL, inv_div]

private lemma Jfun_W2_26 (z : ℍ) : Jfun (W2_26 • z) = Jfun z := by
  unfold Jfun
  rw [Afun_W2_26, inv_inv]
  ring

private def W2_78 : GL (Fin 2) ℝ := mkGLPos (-20) 1 78 (-4) (by norm_num)
private def W3_78 : GL (Fin 2) ℝ := mkGLPos 9 1 78 9 (by norm_num)
private def W78 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 78 0 (by norm_num)

private lemma Ffun_W78 (z : ℍ) : Ffun (W78 • z) = Ffun z := by
  have h1 : W78 • z = W26 • scaleH 3 (by decide) z := by
    ext
    rw [W78, W26, coe_mkGLPos_smul, coe_mkGLPos_smul, coe_scaleH]
    push_cast; ring
  have h3 : scaleH 3 (by decide) (W78 • z) = W26 • z := by
    ext
    rw [coe_scaleH, W78, W26, coe_mkGLPos_smul, coe_mkGLPos_smul]
    push_cast
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hz]
    ring
  unfold Ffun
  rw [h3, h1, Jfun_W26, Jfun_W26]
  ring

private lemma Ffun_W3_78 (z : ℍ) : Ffun (W3_78 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (3, 1, 26, 9) (by decide)
  let g3 : SL(2, ℤ) := mkSL (9, 1, 26, 3) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg3 : g3 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g3, mkSL_10]
  have hden0 : (78 * (z : ℂ) + 9) ≠ 0 := by
    intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
  have hden3 : (26 * (z : ℂ) + 3) ≠ 0 := by
    intro h; exact hden0 (by linear_combination 3 * h)
  have h1 : W3_78 • z = g1 • scaleH 3 (by decide) z := by
    ext
    rw [W3_78, coe_mkGLPos_smul, coe_sl_smul, coe_scaleH]
    simp only [g1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h3 : scaleH 3 (by decide) (W3_78 • z) = g3 • z := by
    ext
    rw [coe_scaleH, W3_78, coe_mkGLPos_smul, coe_sl_smul]
    simp only [g3, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 hden3]
    ring
  unfold Ffun
  rw [h3, h1, Jfun_Gamma0_26_invariant hg1, Jfun_Gamma0_26_invariant hg3]
  ring

private lemma Ffun_W2_78 (z : ℍ) : Ffun (W2_78 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (107, -9, -416, 35) (by decide)
  let g3 : SL(2, ℤ) := mkSL (81, -7, -104, 9) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg3 : g3 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g3, mkSL_10]
  have h1 : W2_78 • z = g1 • (W2_26 • z) := by
    change W2_78 • z = (mapGL ℝ g1) • (W2_26 • z)
    rw [← mul_smul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W2_78, W2_26, g1, mkGLPos, mkSL_00, mkSL_01, mkSL_10, mkSL_11, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix] <;> norm_num
  have h3 : scaleH 3 (by decide) (W2_78 • z) = g3 • (W2_26 • scaleH 3 (by decide) z) := by
    let w : ℍ := W2_26 • scaleH 3 (by decide) z
    have hdenA : (78 * (z : ℂ) + -4) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hdenB : (26 * (3 * (z : ℂ)) - 12) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hdenB' : (-12 + (z : ℂ) * 78) ≠ 0 := by convert hdenB using 1; ring
    have hinner : (w : ℂ) = (2 * (3 * (z : ℂ)) - 1) / (26 * (3 * (z : ℂ)) - 12) := by
      dsimp [w]; rw [W2_26, coe_mkGLPos_smul, coe_scaleH]; push_cast; ring
    have hdenC : (-(104 : ℂ) * ((2 * (3 * (z : ℂ)) - 1) / (26 * (3 * (z : ℂ)) - 12)) + 9) ≠ 0 := by
      have h : UpperHalfPlane.denom g3 w ≠ 0 := UpperHalfPlane.denom_ne_zero (mapGL ℝ g3) w
      rw [coe_sl_denom, hinner] at h
      simp only [g3, mkSL_10, mkSL_11] at h
      push_cast at h
      exact h
    ext
    change ((scaleH 3 (by decide) (W2_78 • z) : ℍ) : ℂ) = ((g3 • w : ℍ) : ℂ)
    rw [coe_scaleH, W2_78, coe_mkGLPos_smul, coe_sl_smul, hinner]
    simp only [g3, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hdenA hdenC]
    set D : ℂ := 26 * (3 * (z : ℂ)) - 12
    field_simp [hdenB]
    dsimp [D]
    ring
  unfold Ffun
  rw [h3, h1, Jfun_Gamma0_26_invariant hg1, Jfun_W2_26, Jfun_Gamma0_26_invariant hg3, Jfun_W2_26]

private lemma smul_scale_pos {c : ℝ} (hc : 0 < c) (M N : GL (Fin 2) ℝ)
    (hMN : ∀ i j, (M : Matrix (Fin 2) (Fin 2) ℝ) i j = c * (N : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (hM : 0 < M.det.val) (hN : 0 < N.det.val) (z : ℍ) :
    M • z = N • z := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hM, UpperHalfPlane.coe_smul_of_det_pos hN]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hMN]
  push_cast
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hd : ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero N z
  have hd' : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := by
    have : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
        (c : ℂ) * (((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
          ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hc' hd
  field_simp [hc', hd, hd']

/-! General squarefree cusp decomposition for `Gamma0 78`:
For any `m ∣ 78`, we have an Atkin-Lehner matrix `W_m = B_m * diag(m, 1)` with `B_m ∈ SL(2, ℤ)`
such that `Ffun (W_m • z) = Ffun z`. -/

private structure ALData (m : ℕ) where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  hdet : (m : ℤ) * x * w - ((78 / m : ℕ) : ℤ) * y * z = 1
  W : GL (Fin 2) ℝ
  hW_det : 0 < W.det.val
  hW_eq : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(m : ℝ) * x, (y : ℝ); (78 : ℝ) * z, (m : ℝ) * w]
  hF_inv : ∀ τ : ℍ, Ffun (W • τ) = Ffun τ

private def alDataOfDiv (m : ℕ) (hm : m ∣ 78) : ALData m :=
  if h1 : m = 1 then
    h1 ▸ {
      x := 1, y := 0, z := 0, w := 1, hdet := by decide,
      W := 1, hW_det := by simp,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp,
      hF_inv := fun τ => by simp
    }
  else if h2 : m = 2 then
    h2 ▸ {
      x := -10, y := 1, z := 1, w := -2, hdet := by decide,
      W := W2_78, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W2_78, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W2_78
    }
  else if h3 : m = 3 then
    h3 ▸ {
      x := 3, y := 1, z := 1, w := 3, hdet := by decide,
      W := W3_78, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W3_78, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W3_78
    }
  else if h6 : m = 6 then
    h6 ▸ {
      x := -17, y := -11, z := 5, w := 7, hdet := by decide,
      W := W2_78 * W3_78,
      hW_det := by
        rw [map_mul, Units.val_mul]
        exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _),
      hW_eq := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [W2_78, W3_78, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      hF_inv := fun τ => by rw [mul_smul, Ffun_W2_78, Ffun_W3_78]
    }
  else if h13 : m = 13 then
    h13 ▸ {
      x := -11, y := 17, z := 7, w := -5, hdet := by decide,
      W := mkGLPos (-143) 17 546 (-65) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W2_78 * W3_78 * W78) • τ =
            mkGLPos (-143) 17 546 (-65) (by norm_num) • τ := by
          refine smul_scale_pos (c := 6) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_78, W3_78, W78, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _))
              (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, mul_smul, Ffun_W2_78, Ffun_W3_78, Ffun_W78]
    }
  else if h26 : m = 26 then
    h26 ▸ {
      x := 1, y := -3, z := 3, w := -1, hdet := by decide,
      W := mkGLPos 26 (-3) 234 (-26) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos]; norm_num,
      hF_inv := fun τ => by
        have hM : (W3_78 * W78) • τ = mkGLPos 26 (-3) 234 (-26) (by norm_num) • τ := by
          refine smul_scale_pos (c := 3) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W3_78, W78, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W3_78, Ffun_W78]
    }
  else if h39 : m = 39 then
    h39 ▸ {
      x := 1, y := 10, z := -2, w := -1, hdet := by decide,
      W := mkGLPos 39 10 (-156) (-39) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos]; norm_num,
      hF_inv := fun τ => by
        have hM : (W2_78 * W78) • τ = mkGLPos 39 10 (-156) (-39) (by norm_num) • τ := by
          refine smul_scale_pos (c := 2) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_78, W78, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W2_78, Ffun_W78]
    }
  else if h78 : m = 78 then
    h78 ▸ {
      x := 0, y := -1, z := 1, w := 0, hdet := by decide,
      W := W78, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W78, mkGLPos],
      hF_inv := Ffun_W78
    }
  else
    False.elim (by
      have : m ∈ ({1, 2, 3, 6, 13, 26, 39, 78} : Finset ℕ) := by
        have hle : m ≤ 78 := Nat.le_of_dvd (by decide) hm
        interval_cases m <;> simp_all
      simp_all)

private lemma exists_cusp_decomp_78 (g : SL(2, ℤ)) :
    ∃ (γ₀ : SL(2, ℤ)) (W U : GL (Fin 2) ℝ),
      γ₀ ∈ Gamma0 78 ∧
      (∀ τ : ℍ, Ffun (W • τ) = Ffun τ) ∧
      0 < U.det.val ∧ U 1 0 = 0 ∧
      mapGL ℝ g = mapGL ℝ γ₀ * W * U := by
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let e : ℕ := Int.gcd c 78
  have he_dvd78 : e ∣ 78 := Nat.gcd_dvd_right _ _
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd78 (by decide)
  let m : ℕ := 78 / e
  have hm_dvd78 : m ∣ 78 := Nat.div_dvd_of_dvd he_dvd78
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd78 (by decide)
  have hem : e * m = 78 := Nat.mul_div_cancel' he_dvd78
  have h78divm : 78 / m = e := by rw [← hem, Nat.mul_div_cancel _ hm_pos]
  have hcop_em : Nat.Coprime e m := by
    have hle : e ≤ 78 := Nat.le_of_dvd (by decide) he_dvd78
    have hcop_all : ∀ k ≤ 78, k ∣ 78 → Nat.Coprime k (78 / k) := by decide
    exact hcop_all e hle he_dvd78
  have he_dvdc : (e : ℤ) ∣ c := Int.gcd_dvd_left c 78
  have hcop_cm : IsCoprime c (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc_gcd : Nat.gcd (c.natAbs) m = 1 := by
      rcases he_dvdc with ⟨c', hc'⟩
      have hc'abs : c.natAbs = e * c'.natAbs := by
        rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
      have hcop_c'm : Nat.Coprime c'.natAbs m := by
        have hg1 : Nat.gcd (e * c'.natAbs) (e * m) = e := by
          rw [← hc'abs, hem]; exact rfl
        rw [Nat.gcd_mul_left] at hg1
        have : Nat.gcd c'.natAbs m = 1 := by
          have := Nat.eq_of_mul_eq_mul_left he_pos (hg1.trans (mul_one e).symm)
          exact this
        exact this
      rw [hc'abs]
      exact hcop_em.mul_left hcop_c'm
    simpa [Int.gcd] using hc_gcd
  obtain ⟨u, v, huv⟩ := hcop_cm
  let k : ℤ := -d * u
  have hmk : (m : ℤ) ∣ c * k + d := by
    refine ⟨d * v, ?_⟩
    dsimp [k]
    linear_combination -d * huv
  let al := alDataOfDiv m hm_dvd78
  have hBdet : al.x * ((m : ℤ) * al.w) - al.y * ((e : ℤ) * al.z) = 1 := by
    have h := al.hdet
    rw [h78divm] at h
    linear_combination h
  let B : SL(2, ℤ) := mkSL (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w) (by
    simpa [matDet] using hBdet)
  let γ₀ : SL(2, ℤ) := g * (ModularGroup.T ^ k) * B⁻¹
  have hγ₀_mem : γ₀ ∈ Gamma0 78 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmat : slToMat2Z γ₀ =
        matMul (matMul (slToMat2Z g) (1, k, 0, 1)) (matInv (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w)) := by
      rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, slToMat2Z_mkSL]
      have hTk : slToMat2Z (ModularGroup.T ^ k) = (1, k, 0, 1) := by
        simp [slToMat2Z, ModularGroup.coe_T_zpow]
      rw [hTk]
    have h10 : γ₀ 1 0 = c * ((m : ℤ) * al.w) - (c * k + d) * ((e : ℤ) * al.z) := by
      have := congr_arg (fun p => p.2.2.1) hmat
      simp only [slToMat2Z, matMul, matInv] at this
      linear_combination this
    rw [h10]
    rcases he_dvdc with ⟨c', hc'⟩
    rcases hmk with ⟨q, hq⟩
    have hemZ : (e : ℤ) * (m : ℤ) = 78 := by exact_mod_cast hem
    refine ⟨c' * al.w - q * al.z, ?_⟩
    rw [hq, hc']
    linear_combination (c' * al.w - q * al.z) * hemZ
  let U : GL (Fin 2) ℝ := mkGLPos ((m : ℝ)⁻¹) (-(k : ℝ) * (m : ℝ)⁻¹) 0 1 (by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    simp [hmR])
  refine ⟨γ₀, al.W, U, hγ₀_mem, al.hF_inv, mkGLPos_det _ _ _ _ _, by simp [U, mkGLPos], ?_⟩
  have hBmul : mapGL ℝ B = al.W * mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) := by
    apply Units.ext
    ext i j
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hemR : (e : ℝ) * (m : ℝ) = 78 := by exact_mod_cast hem
    fin_cases i <;> fin_cases j <;>
      simp [B, mkSL_00, mkSL_01, mkSL_10, mkSL_11, al.hW_eq, mkGLPos, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    · field_simp [hmR]
    · field_simp [hmR]; rw [← hemR]; ring
  have hUeq : mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) *
      mapGL ℝ (ModularGroup.T ^ (-k)) = U := by
    have hTmat : ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, -(k : ℝ); 0, 1] := by
      set M : SL(2, ℤ) := ModularGroup.T ^ (-k)
      have hT : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -k; 0, 1] :=
        ModularGroup.coe_T_zpow (-k)
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hT]
    apply Units.ext
    ext i j
    change (((mkGLPos ((m : ℝ)⁻¹) 0 0 1 _ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hTmat]
    fin_cases i <;> fin_cases j <;>
      simp [U, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hgeq : g = γ₀ * B * (ModularGroup.T ^ (-k)) := by
    dsimp [γ₀]
    rw [mul_assoc (g * ModularGroup.T ^ k), inv_mul_cancel, mul_one, mul_assoc,
      ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  calc mapGL ℝ g
      = mapGL ℝ (γ₀ * B * (ModularGroup.T ^ (-k))) := by rw [← hgeq]
    _ = mapGL ℝ γ₀ * (mapGL ℝ B * mapGL ℝ (ModularGroup.T ^ (-k))) := by
        simp [map_mul, mul_assoc]
    _ = mapGL ℝ γ₀ * al.W * U := by
        rw [hBmul, mul_assoc, hUeq, mul_assoc]

/-! ### Section 5: Exact q-expansion cancellation via truncated `List ℤ` polynomials -/

private def evalPoly (cs : List ℤ) (q : ℂ) : ℂ :=
  match cs with
  | [] => 0
  | c :: rest => (c : ℂ) + q * evalPoly rest q

private def addPoly : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addPoly as bs

private def negPoly (a : List ℤ) : List ℤ := a.map (- ·)

private def subPoly (a b : List ℤ) : List ℤ := addPoly a (negPoly b)

private def scalePoly (k : ℤ) (a : List ℤ) : List ℤ := a.map (k * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => addPoly (scalePoly a b) (0 :: mulPoly as b)

private def shiftPoly (n : ℕ) (a : List ℤ) : List ℤ := List.replicate n 0 ++ a

private def addPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (addPoly a b).take N
private def subPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (subPoly a b).take N
private def scalePolyN (N : ℕ) (k : ℤ) (a : List ℤ) : List ℤ := (scalePoly k a).take N
private def shiftPolyN (N : ℕ) (n : ℕ) (a : List ℤ) : List ℤ := (shiftPoly n a).take N
private def mulPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (mulPoly (a.take N) (b.take N)).take N

private def powPolyN (N : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => [1].take N
  | n + 1 => mulPolyN N a (powPolyN N a n)

private lemma evalPoly_add (a b : List ℤ) (q : ℂ) :
    evalPoly (addPoly a b) q = evalPoly a q + evalPoly b q := by
  induction a generalizing b with
  | nil => simp [addPoly, evalPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [addPoly, evalPoly]
    | cons y ys =>
      simp [addPoly, evalPoly, ih]
      ring

private lemma evalPoly_neg (a : List ℤ) (q : ℂ) :
    evalPoly (negPoly a) q = -evalPoly a q := by
  induction a with
  | nil => simp [negPoly, evalPoly]
  | cons x xs ih =>
    simp only [negPoly, List.map_cons, evalPoly, Int.cast_neg]
    rw [← negPoly, ih]
    ring

private lemma evalPoly_sub (a b : List ℤ) (q : ℂ) :
    evalPoly (subPoly a b) q = evalPoly a q - evalPoly b q := by
  rw [subPoly, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

private lemma evalPoly_scale (k : ℤ) (a : List ℤ) (q : ℂ) :
    evalPoly (scalePoly k a) q = (k : ℂ) * evalPoly a q := by
  induction a with
  | nil => simp [scalePoly, evalPoly]
  | cons x xs ih =>
    simp only [scalePoly, List.map_cons, evalPoly, Int.cast_mul]
    rw [← scalePoly, ih]
    ring

private lemma evalPoly_mul (a b : List ℤ) (q : ℂ) :
    evalPoly (mulPoly a b) q = evalPoly a q * evalPoly b q := by
  induction a with
  | nil => simp [mulPoly, evalPoly]
  | cons x xs ih =>
    simp [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, ih]
    ring

private lemma evalPoly_shift (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly (shiftPoly n a) q = q ^ n * evalPoly a q := by
  induction n with
  | zero => simp [shiftPoly]
  | succ k ih =>
    simp only [shiftPoly, List.replicate_succ, List.cons_append, evalPoly, Int.cast_zero, zero_add]
    rw [← shiftPoly, ih, pow_succ']
    ring

private lemma evalPoly_split (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly a q = evalPoly (a.take n) q + q ^ n * evalPoly (a.drop n) q := by
  induction n generalizing a with
  | zero => simp [evalPoly]
  | succ k ih =>
    cases a with
    | nil => simp [evalPoly]
    | cons x xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, evalPoly]
      rw [ih xs]
      ring

private lemma evalPoly_zero_of_all_zero {l : List ℤ} (h : l.all (· == 0) = true) (q : ℂ) :
    evalPoly l q = 0 := by
  induction l with
  | nil => simp [evalPoly]
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalPoly, h.1, ih h.2]

private lemma evalPoly_bound (cs : List ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖evalPoly cs q‖ ≤ C := by
  induction cs with
  | nil => exact ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  | cons c rest ih =>
    obtain ⟨C, hC, hrest⟩ := ih
    refine ⟨|(c : ℝ)| + C, by positivity, fun q hq => ?_⟩
    simp only [evalPoly]
    calc ‖(c : ℂ) + q * evalPoly rest q‖
        ≤ ‖(c : ℂ)‖ + ‖q * evalPoly rest q‖ := norm_add_le _ _
      _ = |(c : ℝ)| + ‖q‖ * ‖evalPoly rest q‖ := by simp
      _ ≤ |(c : ℝ)| + 1 * C := by gcongr; exact hrest q hq
      _ = |(c : ℝ)| + C := by ring

private def PolyApprox (N : ℕ) (f : ℂ → ℂ) (cs : List ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q - evalPoly cs q‖ ≤ C * ‖q‖ ^ N

private lemma polyApprox_bound {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q‖ ≤ B := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cp, hCp, hp⟩ := evalPoly_bound cs
  refine ⟨Cp + C, by positivity, fun q hq => ?_⟩
  have h1 : ‖f q‖ ≤ ‖evalPoly cs q‖ + ‖f q - evalPoly cs q‖ := by
    simpa using norm_add_le (evalPoly cs q) (f q - evalPoly cs q)
  have hqN : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  have h2 := hf q hq
  have h3 := hp q hq
  nlinarith

private lemma polyApprox_take {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    PolyApprox N f (cs.take N) := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound (cs.drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hsp : f q - evalPoly (cs.take N) q = (f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q := by
    rw [evalPoly_split N cs q]; ring
  rw [hsp]
  calc ‖(f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q‖
      ≤ ‖f q - evalPoly cs q‖ + ‖q ^ N * evalPoly (cs.drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly cs q‖ + ‖q‖ ^ N * ‖evalPoly (cs.drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_self (N : ℕ) (cs : List ℤ) :
    PolyApprox N (evalPoly cs) (cs.take N) :=
  polyApprox_take ⟨0, le_rfl, fun q _ => by simp⟩

private lemma polyApprox_congr {N : ℕ} {f : ℂ → ℂ} {a b : List ℤ}
    (h : PolyApprox N f a) (hab : ((subPoly a b).take N).all (· == 0) = true) :
    PolyApprox N f b := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound ((subPoly a b).drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hdiff : evalPoly a q - evalPoly b q = q ^ N * evalPoly ((subPoly a b).drop N) q := by
    rw [← evalPoly_sub, evalPoly_split N (subPoly a b) q, evalPoly_zero_of_all_zero hab q, zero_add]
  have hrew : f q - evalPoly b q = (f q - evalPoly a q) + (evalPoly a q - evalPoly b q) := by ring
  rw [hrew, hdiff]
  calc ‖(f q - evalPoly a q) + q ^ N * evalPoly ((subPoly a b).drop N) q‖
      ≤ ‖f q - evalPoly a q‖ + ‖q ^ N * evalPoly ((subPoly a b).drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly a q‖ + ‖q‖ ^ N * ‖evalPoly ((subPoly a b).drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_add {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q + g q) (addPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_add]
  have hrew : f q + g q - (evalPoly a q + evalPoly b q) = (f q - evalPoly a q) + (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) + (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_add_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_sub {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q - g q) (subPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_sub]
  have hrew : f q - g q - (evalPoly a q - evalPoly b q) = (f q - evalPoly a q) - (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) - (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_sub_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_scale {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℤ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => (k : ℂ) * f q) (scalePolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨|(k : ℝ)| * C, by positivity, fun q hq => ?_⟩
  rw [evalPoly_scale, ← mul_sub, norm_mul]
  have hk : ‖(k : ℂ)‖ = |(k : ℝ)| := by simp
  rw [hk]
  calc |(k : ℝ)| * ‖f q - evalPoly a q‖ ≤ |(k : ℝ)| * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = (|(k : ℝ)| * C) * ‖q‖ ^ N := by ring

private lemma polyApprox_shift {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℕ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => q ^ k * f q) (shiftPolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun q hq => ?_⟩
  rw [evalPoly_shift, ← mul_sub, norm_mul, norm_pow]
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  calc ‖q‖ ^ k * ‖f q - evalPoly a q‖ ≤ 1 * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = C * ‖q‖ ^ N := one_mul _

private lemma polyApprox_mul {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q * g q) (mulPolyN N a b) := by
  have hf' := polyApprox_take hf
  have hg' := polyApprox_take hg
  apply polyApprox_take
  obtain ⟨Bf, hBf, hbf⟩ := polyApprox_bound hf'
  obtain ⟨C1, hC1, h1⟩ := hf'
  obtain ⟨C2, hC2, h2⟩ := hg'
  obtain ⟨Bb, hBb, hbb⟩ := evalPoly_bound (b.take N)
  refine ⟨C1 * Bb + Bf * C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_mul]
  have hrew : f q * g q - evalPoly (a.take N) q * evalPoly (b.take N) q =
      (f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
      f q * (g q - evalPoly (b.take N) q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
          f q * (g q - evalPoly (b.take N) q)‖
      ≤ ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q‖ +
        ‖f q * (g q - evalPoly (b.take N) q)‖ := norm_add_le _ _
    _ = ‖f q - evalPoly (a.take N) q‖ * ‖evalPoly (b.take N) q‖ +
        ‖f q‖ * ‖g q - evalPoly (b.take N) q‖ := by rw [norm_mul, norm_mul]
    _ ≤ (C1 * ‖q‖ ^ N) * Bb + Bf * (C2 * ‖q‖ ^ N) := by
        gcongr; exact h1 q hq; exact hbb q hq; exact hbf q hq; exact h2 q hq
    _ = (C1 * Bb + Bf * C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_pow {N : ℕ} {f : ℂ → ℂ} {a : List ℤ}
    (hf : PolyApprox N f a) (m : ℕ) :
    PolyApprox N (fun q => f q ^ m) (powPolyN N a m) := by
  induction m with
  | zero =>
    simpa [powPolyN, evalPoly] using polyApprox_self N [1]
  | succ k ih =>
    simpa [powPolyN, pow_succ'] using polyApprox_mul hf ih

private def oneAddQk (k : ℕ) : List ℤ := addPoly [1] (shiftPoly k [1])

private lemma evalPoly_oneAddQk (k : ℕ) (q : ℂ) :
    evalPoly (oneAddQk k) q = 1 + q ^ k := by
  simp [oneAddQk, evalPoly_add, evalPoly_shift, evalPoly]

private def P12Trunc : List ℤ := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236]

private lemma polyApprox_P12 :
    PolyApprox 14 (fun q => ∏ k ∈ Finset.range 12, (1 + q ^ (k + 1)) ^ 2) P12Trunc := by
  have hstep {f : ℂ → ℂ} {a b : List ℤ} (k : ℕ) (hf : PolyApprox 14 f a)
      (hchk : ((subPoly (mulPolyN 14 a (powPolyN 14 (oneAddQk k) 2)) b).take 14).all (· == 0) = true) :
      PolyApprox 14 (fun q => f q * (1 + q ^ k) ^ 2) b := by
    have hfac : PolyApprox 14 (fun q => (1 + q ^ k) ^ 2) (powPolyN 14 (oneAddQk k) 2) :=
      polyApprox_pow ⟨0, le_rfl, fun q _ => by simp [evalPoly_oneAddQk]⟩ 2
    exact polyApprox_congr (polyApprox_mul hf hfac) hchk
  have h0 : PolyApprox 14 (fun _ => (1 : ℂ)) [1] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have h1 := hstep 1 h0 (b := [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h2 := hstep 2 h1 (b := [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h3 := hstep 3 h2 (b := [1, 2, 3, 6, 7, 8, 10, 8, 7, 6, 3, 2, 1, 0]) (by decide)
  have h4 := hstep 4 h3 (b := [1, 2, 3, 6, 9, 12, 16, 20, 22, 24, 26, 24, 22, 20]) (by decide)
  have h5 := hstep 5 h4 (b := [1, 2, 3, 6, 9, 14, 20, 26, 34, 42, 51, 58, 65, 70]) (by decide)
  have h6 := hstep 6 h5 (b := [1, 2, 3, 6, 9, 14, 22, 30, 40, 54, 69, 86, 106, 124]) (by decide)
  have h7 := hstep 7 h6 (b := [1, 2, 3, 6, 9, 14, 22, 32, 44, 60, 81, 104, 134, 168]) (by decide)
  have h8 := hstep 8 h7 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 64, 87, 116, 152, 196]) (by decide)
  have h9 := hstep 9 h8 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 91, 122, 164, 214]) (by decide)
  have h10 := hstep 10 h9 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 126, 170, 226]) (by decide)
  have h11 := hstep 11 h10 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 174, 232]) (by decide)
  have h12 := hstep 12 h11 (b := P12Trunc) (by decide)
  convert h12 using 1
  ext q
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]

private def Q11Poly : List ℤ := [1, -2, 1, -2, 4, -4, 5, -6, 9, -12, 13, -16]

private def J1Poly : List ℤ := [1, 0, 4, 4, 10, 12, 26, 28, 51, 60, 102, 116, 189, 220]

private def J3Poly : List ℤ := [1, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 10]

private def substPow3 : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: 0 :: substPow3 cs

private lemma evalPoly_substPow3 (a : List ℤ) (q : ℂ) :
    evalPoly (substPow3 a) q = evalPoly a (q ^ 3) := by
  induction a with
  | nil => simp [substPow3, evalPoly]
  | cons c cs ih =>
    simp [substPow3, evalPoly, ih]
    ring

private lemma P12_mul_Q11_check :
    ((subPoly (mulPolyN 12 P12Trunc Q11Poly) [1]).take 12).all (· == 0) = true := by decide

private lemma J1_match_check :
    ((subPoly (addPolyN 14 (subPolyN 14 P12Trunc (shiftPolyN 14 1 [2])) (shiftPolyN 14 2 Q11Poly))
      J1Poly).take 14).all (· == 0) = true := by decide

private lemma J3_match_check :
    ((subPoly (substPow3 J1Poly) J3Poly).take 15).all (· == 0) = true := by decide

private lemma polyApprox_Phi :
    PolyApprox 13
      (fun q =>
        let S₀ := q ^ 2 * evalPoly J1Poly q + evalPoly J3Poly q + 3 * q ^ 3
        let P₀ := evalPoly J1Poly q * evalPoly J3Poly q
        S₀ ^ 4 + 8 * q ^ 2 * P₀ * S₀ ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2)
      [] := by
  let S13 : List ℤ := [1, 0, 1, 3, 4, 4, 14, 12, 26, 32, 51, 60, 112]
  let P13 : List ℤ := [1, 0, 4, 4, 10, 12, 30, 28, 67, 80, 142, 180, 319]
  let S2 : List ℤ := [1, 0, 2, 6, 9, 14, 45, 56, 120, 204, 354, 548, 1018]
  let S4 : List ℤ := [1, 0, 4, 12, 22, 52, 162, 276, 669, 1424, 2866, 5620, 11653]
  let P4 : List ℤ := [1, 0, 4, 4, 6, 12, 30, 28, 67, 80, 142, 180, 319]
  let P4_2 : List ℤ := [1, 0, 8, 8, 28, 56, 124, 200, 506, 768, 1548, 2592, 4790]
  let T2 : List ℤ := [0, 0, 8, 0, 48, 80, 216, 464, 1240, 2080, 5160, 9376, 19120]
  let T3 : List ℤ := [1, 0, 12, 12, 70, 132, 378, 740, 1909, 3504, 8026, 14996, 30773]
  have hJ1 : PolyApprox 13 (evalPoly J1Poly) J1Poly := ⟨0, le_rfl, fun q _ => by simp⟩
  have hJ3 : PolyApprox 13 (evalPoly J3Poly) J3Poly := ⟨0, le_rfl, fun q _ => by simp⟩
  have h3 : PolyApprox 13 (fun q => q ^ 3 * (3 : ℂ)) (shiftPolyN 13 3 [3]) :=
    polyApprox_shift 3 ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hS : PolyApprox 13 (fun q => q ^ 2 * evalPoly J1Poly q + evalPoly J3Poly q + 3 * q ^ 3) S13 := by
    have h1 := polyApprox_congr (polyApprox_add (polyApprox_add (polyApprox_shift 2 hJ1) hJ3) h3)
      (b := S13) (by decide)
    convert h1 using 1; ext q; ring
  have hP : PolyApprox 13 (fun q => evalPoly J1Poly q * evalPoly J3Poly q) P13 :=
    polyApprox_congr (polyApprox_mul hJ1 hJ3) (b := P13) (by decide)
  have hS2 : PolyApprox 13 (fun q => (q ^ 2 * evalPoly J1Poly q + evalPoly J3Poly q + 3 * q ^ 3) ^ 2) S2 := by
    have h1 := polyApprox_congr (polyApprox_mul hS hS) (b := S2) (by decide)
    convert h1 using 1; ext q; ring
  have hS4 : PolyApprox 13 (fun q => (q ^ 2 * evalPoly J1Poly q + evalPoly J3Poly q + 3 * q ^ 3) ^ 4) S4 := by
    have h1 := polyApprox_congr (polyApprox_mul hS2 hS2) (b := S4) (by decide)
    convert h1 using 1; ext q; ring
  have h4 : PolyApprox 13 (fun q => q ^ 4 * (4 : ℂ)) (shiftPolyN 13 4 [4]) :=
    polyApprox_shift 4 ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hP4 : PolyApprox 13 (fun q => evalPoly J1Poly q * evalPoly J3Poly q - 4 * q ^ 4) P4 := by
    have h1 := polyApprox_congr (polyApprox_sub hP h4) (b := P4) (by decide)
    convert h1 using 1; ext q; ring
  have hP4_2 : PolyApprox 13 (fun q => (evalPoly J1Poly q * evalPoly J3Poly q - 4 * q ^ 4) ^ 2) P4_2 := by
    have h1 := polyApprox_congr (polyApprox_mul hP4 hP4) (b := P4_2) (by decide)
    convert h1 using 1; ext q; ring
  have hT2 : PolyApprox 13
      (fun q => 8 * q ^ 2 * (evalPoly J1Poly q * evalPoly J3Poly q) *
        (q ^ 2 * evalPoly J1Poly q + evalPoly J3Poly q + 3 * q ^ 3) ^ 2) T2 := by
    have h1 := polyApprox_congr (polyApprox_mul (polyApprox_shift 2 (polyApprox_scale 8 hP)) hS2)
      (b := T2) (by decide)
    convert h1 using 1; ext q; ring
  have hT3 : PolyApprox 13
      (fun q => (evalPoly J1Poly q * evalPoly J3Poly q) *
        (evalPoly J1Poly q * evalPoly J3Poly q - 4 * q ^ 4) ^ 2) T3 :=
    polyApprox_congr (polyApprox_mul hP hP4_2) (b := T3) (by decide)
  exact polyApprox_congr (polyApprox_sub (polyApprox_add hS4 hT2) hT3) (b := []) (by decide)

/-! Elementary infinite product tail bound: `∏_{n ≥ 14} (1 + a_n) = 1 + O(q^14)` -/

private lemma finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hP : ‖∏ j ∈ s, (1 + a j)‖ ≤ ∏ j ∈ s, (1 + ‖a j‖) := by
      calc ‖∏ j ∈ s, (1 + a j)‖
          = ∏ j ∈ s, ‖1 + a j‖ := norm_prod _ _
        _ ≤ ∏ j ∈ s, (1 + ‖a j‖) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => by simpa using norm_add_le (1 : ℂ) (a j))
    have hrew : (1 + a i) * (∏ j ∈ s, (1 + a j)) - 1 =
        ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by ring
    rw [hrew]
    calc ‖((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))‖
        ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i * (∏ j ∈ s, (1 + a j))‖ := norm_add_le _ _
      _ = ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i‖ * ‖∏ j ∈ s, (1 + a j)‖ := by rw [norm_mul]
      _ ≤ ((∏ j ∈ s, (1 + ‖a j‖)) - 1) + ‖a i‖ * (∏ j ∈ s, (1 + ‖a j‖)) := by gcongr
      _ = (1 + ‖a i‖) * (∏ j ∈ s, (1 + ‖a j‖)) - 1 := by ring

private lemma tprod_sub_one_le_exp {a : ℕ → ℂ} (hsum : Summable (fun n => ‖a n‖)) :
    ‖(∏' n : ℕ, (1 + a n)) - 1‖ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
  have hmul : Multipliable (fun n : ℕ => 1 + a n) := multipliable_one_add_of_summable hsum
  have htend : Tendsto (fun s : Finset ℕ => ‖(∏ i ∈ s, (1 + a i)) - 1‖) atTop
      (𝓝 ‖(∏' n : ℕ, (1 + a n)) - 1‖) :=
    (hmul.hasProd.sub_const 1).norm
  refine le_of_tendsto htend (Eventually.of_forall fun s => ?_)
  calc ‖(∏ i ∈ s, (1 + a i)) - 1‖
      ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := finset_prod_sub_one_le s a
    _ ≤ (∏ i ∈ s, Real.exp ‖a i‖) - 1 := by
        gcongr with i _
        linarith [Real.add_one_le_exp ‖a i‖]
    _ = Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
        gcongr
        exact hsum.sum_le_tsum s (fun _ _ => norm_nonneg _)

private lemma prod_tail_bound {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
    let P12 := ∏ k ∈ Finset.range 12, (1 + q ^ (k + 1)) ^ 2
    ‖P - P12‖ ≤ ‖P12‖ * (8 * ‖q‖ ^ 14) := by
  intro P P12
  have hq1 : ‖q‖ < 1 := by linarith
  let f : ℕ → ℂ := fun n => if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2
  let a : ℕ → ℂ := fun n => if 13 ∣ n + 14 then 0 else 2 * q ^ (n + 14) + q ^ (2 * (n + 14))
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 3 * ‖q‖ ^ 14 * ‖q‖ ^ n := by
    intro n
    dsimp [a]
    split_ifs
    · simp; positivity
    · calc ‖2 * q ^ (n + 14) + q ^ (2 * (n + 14))‖
          ≤ ‖2 * q ^ (n + 14)‖ + ‖q ^ (2 * (n + 14))‖ := norm_add_le _ _
        _ = 2 * ‖q‖ ^ (n + 14) + ‖q‖ ^ (2 * (n + 14)) := by simp [norm_pow]
        _ ≤ 2 * ‖q‖ ^ (n + 14) + ‖q‖ ^ (n + 14) := by
            refine add_le_add le_rfl ?_
            rw [two_mul, pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
        _ = 3 * ‖q‖ ^ 14 * ‖q‖ ^ n := by rw [pow_add]; ring
  have hgeom : Summable (fun n : ℕ => 3 * ‖q‖ ^ 14 * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq1).mul_left _
  have hsum : Summable (fun n : ℕ => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha_le hgeom
  have hP_split : P = P12 * ∏' n : ℕ, (1 + a n) := by
    let g1 : ℕ → ℂ := fun n => if n < 13 then f n else 1
    let g2 : ℕ → ℂ := fun n => if n < 13 then 1 else f n
    have hg1_supp : (Function.mulSupport g1).Finite :=
      (Finset.range 13).finite_toSet.subset (fun n hn => by
        rw [Function.mem_mulSupport] at hn
        by_contra h
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
        have : ¬ n < 13 := not_lt.mpr h
        simp [g1, this] at hn)
    have hg1_m : Multipliable g1 := multipliable_of_hasFiniteMulSupport hg1_supp
    have hg2_m : Multipliable g2 := by
      have hfn : (fun n : ℕ => (1 : ℂ) + if n < 13 then 0 else a (n - 13)) = g2 := by
        ext n; dsimp [g2, f, a]
        by_cases hlt : n < 13
        · simp [hlt]
        · have h1 : n - 13 + 14 = n + 1 := by omega
          simp only [hlt, ↓reduceIte, h1]
          split_ifs <;> ring
      rw [← hfn]
      refine multipliable_one_add_of_summable (f := fun n => if n < 13 then (0 : ℂ) else a (n - 13)) ?_
      have hsum_shift : Summable (fun n : ℕ => ‖if n < 13 then (0 : ℂ) else a (n - 13)‖) := by
        rw [← summable_nat_add_iff 13]
        refine hsum.congr fun n => ?_
        have : ¬ n + 13 < 13 := by omega
        simp [this]
      exact hsum_shift
    have hmul : (∏' n : ℕ, f n) = (∏' n : ℕ, g1 n) * (∏' n : ℕ, g2 n) := by
      rw [← hg1_m.tprod_mul hg2_m]
      congr 1; ext n; dsimp [g1, g2]; split_ifs <;> ring
    have hg1_eq : (∏' n : ℕ, g1 n) = P12 := by
      rw [tprod_eq_prod (s := Finset.range 13) (fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        simp [g1, not_lt.mpr hn])]
      rw [Finset.prod_range_succ]
      have h12 : g1 12 = 1 := by simp [g1, f]
      rw [h12, mul_one]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k < 12 := Finset.mem_range.mp hk
      have hlt : k < 13 := by omega
      have hnd : ¬ (13 ∣ k + 1) := by omega
      simp [g1, f, hlt, hnd]
    have hg2_eq : (∏' n : ℕ, g2 n) = ∏' m : ℕ, (1 + a m) := by
      let e : ℕ → ℕ := fun m => m + 13
      have hinj : Function.Injective e := fun x y hxy => by dsimp [e] at hxy; omega
      have hsupp : Function.mulSupport g2 ⊆ Set.range e := by
        intro n hn
        rw [Function.mem_mulSupport] at hn
        have hge : 13 ≤ n := by
          by_contra h; push Not at h; simp [g2, h] at hn
        exact ⟨n - 13, by dsimp [e]; omega⟩
      rw [← hinj.tprod_eq hsupp]
      congr 1; ext m
      have hm : m + 13 + 1 = m + 14 := by omega
      dsimp [e, g2, f, a]
      rw [hm]
      split_ifs <;> ring
    change (∏' n : ℕ, f n) = _
    rw [hmul, hg1_eq, hg2_eq]
  have htsum_le : ∑' n : ℕ, ‖a n‖ ≤ 4 * ‖q‖ ^ 14 := by
    calc ∑' n : ℕ, ‖a n‖
        ≤ ∑' n : ℕ, (3 * ‖q‖ ^ 14 * ‖q‖ ^ n) := hsum.tsum_le_tsum ha_le hgeom
      _ = 3 * ‖q‖ ^ 14 * (1 - ‖q‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hq1]
      _ ≤ 3 * ‖q‖ ^ 14 * (4 / 3) := by
          gcongr
          have h1 : (3 / 4 : ℝ) ≤ 1 - ‖q‖ := by linarith
          have h2 : (1 - ‖q‖)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          linarith
      _ = 4 * ‖q‖ ^ 14 := by ring
  have hexp_le : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 8 * ‖q‖ ^ 14 := by
    have hx0 : 0 ≤ ∑' n : ℕ, ‖a n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    have hq14 : ‖q‖ ^ 14 ≤ 1 / 4 := by
      calc ‖q‖ ^ 14 ≤ (1 / 4 : ℝ) ^ 14 := pow_le_pow_left₀ (norm_nonneg _) hq 14
        _ ≤ 1 / 4 := by norm_num
    have hx1 : ∑' n : ℕ, ‖a n‖ ≤ 1 := by linarith
    have he2 : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 2 * (∑' n : ℕ, ‖a n‖) := by
      have hb := Real.exp_bound (x := ∑' n : ℕ, ‖a n‖) (n := 1)
        (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, abs_of_nonneg hx0] at hb
      have habs := (abs_le.mp hb).2
      have hconst : (1 + 1 : ℝ) / (1 * 1) = 2 := by norm_num
      linarith
    linarith
  have hT := (tprod_sub_one_le_exp hsum).trans hexp_le
  rw [hP_split]
  have hrew : P12 * (∏' n, (1 + a n)) - P12 = P12 * ((∏' n, (1 + a n)) - 1) := by ring
  rw [hrew, norm_mul]
  gcongr

private lemma Jfun_poly_approx :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ z : ℍ, let q := cexp (2 * π * I * (z : ℂ))
        ‖q‖ ≤ r₀ → ‖q * Jfun z - evalPoly J1Poly q‖ ≤ K1 * ‖q‖ ^ 14 := by
  obtain ⟨CP12t, hCP12t_nn, hCP12t⟩ := evalPoly_bound P12Trunc
  obtain ⟨CP12_err, hCP12_err_nn, hP12_err⟩ := polyApprox_P12
  have hPQ_approx : PolyApprox 12 (fun q => evalPoly P12Trunc q * evalPoly Q11Poly q) [1] :=
    polyApprox_congr (polyApprox_mul ⟨0, le_rfl, fun _ _ => by simp⟩ ⟨0, le_rfl, fun _ _ => by simp⟩)
      P12_mul_Q11_check
  obtain ⟨CRinv, hCRinv_nn, hCRinv⟩ := hPQ_approx
  have hJ1_approx : PolyApprox 14
      (fun q => evalPoly P12Trunc q - 2 * q + q ^ 2 * evalPoly Q11Poly q) J1Poly := by
    have h1 : PolyApprox 14 (fun q => evalPoly P12Trunc q - q ^ 1 * (2 : ℂ) + q ^ 2 * evalPoly Q11Poly q)
        (addPolyN 14 (subPolyN 14 P12Trunc (shiftPolyN 14 1 [2])) (shiftPolyN 14 2 Q11Poly)) := by
      refine polyApprox_add (polyApprox_sub ⟨0, le_rfl, fun _ _ => by simp⟩ ?_)
        (polyApprox_shift 2 ⟨0, le_rfl, fun _ _ => by simp⟩)
      exact polyApprox_shift 1 ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
    have h2 : PolyApprox 14 (fun q => evalPoly P12Trunc q - 2 * q + q ^ 2 * evalPoly Q11Poly q)
        (addPolyN 14 (subPolyN 14 P12Trunc (shiftPolyN 14 1 [2])) (shiftPolyN 14 2 Q11Poly)) := by
      convert h1 using 1; ext q; ring
    exact polyApprox_congr h2 J1_match_check
  obtain ⟨CRJ1, hCRJ1_nn, hCRJ1⟩ := hJ1_approx
  have hsmall_exists : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      (∀ q : ℂ, ‖q‖ ≤ r₀ →
        1 / 2 ≤ ‖evalPoly P12Trunc q‖ ∧
        CP12_err * ‖q‖ ^ 14 ≤ 1 / 8 ∧
        (CP12t + CP12_err) * (8 * ‖q‖ ^ 14) ≤ 1 / 8) := by
    have hP12_head : P12Trunc.head? = some 1 := by decide
    have hP12_0 : evalPoly P12Trunc 0 = 1 := by
      cases h : P12Trunc with
      | nil => simp [h] at hP12_head
      | cons c rest =>
        rw [h] at hP12_head
        simp only [List.head?_cons, Option.some.injEq] at hP12_head
        simp [evalPoly, hP12_head]
    have hcont : Continuous (fun q : ℂ => evalPoly P12Trunc q) := by
      have : ∀ cs : List ℤ, Continuous (fun q : ℂ => evalPoly cs q) := by
        intro cs; induction cs with
        | nil => simp [evalPoly]; fun_prop
        | cons c rest ih => simp only [evalPoly]; fun_prop
      exact this P12Trunc
    have hnhds : ∀ᶠ q in 𝓝 (0 : ℂ), 1 / 2 ≤ ‖evalPoly P12Trunc q‖ := by
      have ht : Tendsto (fun q : ℂ => ‖evalPoly P12Trunc q‖) (𝓝 0) (𝓝 1) := by
        simpa [hP12_0] using (hcont.continuousAt (x := 0)).norm.tendsto
      exact ht.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδpos, hδ⟩ := hnhds
    let D : ℝ := 8 * (CP12_err + 8 * (CP12t + CP12_err) + 1)
    let r₀ : ℝ := min (min (δ / 2) (1 / 4)) (1 / D)
    have hr₀pos : 0 < r₀ := by positivity
    refine ⟨r₀, hr₀pos, (min_le_left _ _).trans (min_le_right _ _), fun q hq => ?_⟩
    have hq1 : ‖q‖ ≤ 1 := hq.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
    have hqD : ‖q‖ ≤ 1 / D := hq.trans (min_le_right _ _)
    have hq14 : ‖q‖ ^ 14 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1 (by decide)
    refine ⟨?_, ?_, ?_⟩
    · apply hδ
      rw [dist_zero_right]
      have hle : r₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [hq, hle, hδpos]
    · calc CP12_err * ‖q‖ ^ 14 ≤ CP12_err * (1 / D) := by gcongr; exact hq14.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP12t_nn, hCP12_err_nn]
    · calc (CP12t + CP12_err) * (8 * ‖q‖ ^ 14) ≤ (CP12t + CP12_err) * (8 * (1 / D)) := by
            gcongr; exact hq14.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP12t_nn, hCP12_err_nn]
  obtain ⟨r₀, hr₀pos, hr₀_4, hr₀_props⟩ := hsmall_exists
  let C_tail : ℝ := CP12_err + 8 * (CP12t + CP12_err)
  let K1 : ℝ := C_tail + 8 * C_tail + 2 * CRinv + CRJ1
  have hK1_nn : 0 ≤ K1 := by positivity
  refine ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, fun z => ?_⟩
  intro q hq
  have hq4 : ‖q‖ ≤ 1 / 4 := hq.trans hr₀_4
  have hq1 : ‖q‖ ≤ 1 := hq4.trans (by norm_num)
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hP12t_ge, hP12_e1, hP12_e2⟩ := hr₀_props q hq
  let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
  let P12 := ∏ k ∈ Finset.range 12, (1 + q ^ (k + 1)) ^ 2
  have hA : Afun z = q⁻¹ * P := Afun_eq_q_prod z
  have hP12_le : ‖P12‖ ≤ CP12t + CP12_err := by
    have h1 : ‖P12‖ ≤ ‖evalPoly P12Trunc q‖ + ‖P12 - evalPoly P12Trunc q‖ := by
      simpa using norm_add_le (evalPoly P12Trunc q) (P12 - evalPoly P12Trunc q)
    have h2 := hCP12t q hq1
    have h3 := hP12_err q hq1
    have hq14 : ‖q‖ ^ 14 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
    have h4 : CP12_err * ‖q‖ ^ 14 ≤ CP12_err := mul_le_of_le_one_right hCP12_err_nn hq14
    linarith only [h1, h2, h3, h4]
  have hP_sub_P12t : ‖P - evalPoly P12Trunc q‖ ≤ C_tail * ‖q‖ ^ 14 := by
    have hrew : P - evalPoly P12Trunc q = (P - P12) + (P12 - evalPoly P12Trunc q) := by ring
    rw [hrew]
    have h1 := prod_tail_bound hq4
    have h2 := hP12_err q hq1
    calc ‖(P - P12) + (P12 - evalPoly P12Trunc q)‖
        ≤ ‖P - P12‖ + ‖P12 - evalPoly P12Trunc q‖ := norm_add_le _ _
      _ ≤ ‖P12‖ * (8 * ‖q‖ ^ 14) + CP12_err * ‖q‖ ^ 14 := by gcongr
      _ ≤ (CP12t + CP12_err) * (8 * ‖q‖ ^ 14) + CP12_err * ‖q‖ ^ 14 := by gcongr
      _ = C_tail * ‖q‖ ^ 14 := by dsimp [C_tail]; ring
  have hP_ge : 1 / 4 ≤ ‖P‖ := by
    have h1 : ‖evalPoly P12Trunc q‖ - ‖P‖ ≤ ‖P - evalPoly P12Trunc q‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (evalPoly P12Trunc q) P
    have h2 : C_tail * ‖q‖ ^ 14 ≤ 1 / 4 := by
      have : C_tail * ‖q‖ ^ 14 = CP12_err * ‖q‖ ^ 14 + (CP12t + CP12_err) * (8 * ‖q‖ ^ 14) := by
        dsimp [C_tail]; ring
      linarith only [this, hP12_e1, hP12_e2]
    linarith only [h1, hP12t_ge, hP_sub_P12t, h2]
  have hP_ne : P ≠ 0 := by intro h; rw [h, norm_zero] at hP_ge; linarith only [hP_ge]
  have hP12t_ne : evalPoly P12Trunc q ≠ 0 := by intro h; rw [h, norm_zero] at hP12t_ge; linarith only [hP12t_ge]
  have hP12t_inv : ‖(evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q‖ ≤ 2 * CRinv * ‖q‖ ^ 12 := by
    have hrew : (evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q =
        -(evalPoly P12Trunc q)⁻¹ * (evalPoly P12Trunc q * evalPoly Q11Poly q - 1) := by
      field_simp [hP12t_ne]; ring
    rw [hrew, norm_mul, norm_neg, norm_inv]
    have hinv2 : ‖evalPoly P12Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP12t_ge
      linarith only [h]
    have hrem : ‖evalPoly P12Trunc q * evalPoly Q11Poly q - 1‖ ≤ CRinv * ‖q‖ ^ 12 := by
      have h0 := hCRinv q hq1
      rwa [show evalPoly [1] q = 1 by simp [evalPoly]] at h0
    calc ‖evalPoly P12Trunc q‖⁻¹ * ‖evalPoly P12Trunc q * evalPoly Q11Poly q - 1‖
        ≤ 2 * (CRinv * ‖q‖ ^ 12) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 12 := by ring
  have hP_inv_diff : ‖P⁻¹ - (evalPoly P12Trunc q)⁻¹‖ ≤ 8 * C_tail * ‖q‖ ^ 14 := by
    have hrew : P⁻¹ - (evalPoly P12Trunc q)⁻¹ =
        -P⁻¹ * (evalPoly P12Trunc q)⁻¹ * (P - evalPoly P12Trunc q) := by
      field_simp [hP_ne, hP12t_ne]; ring
    rw [hrew, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv]
    have hP4 : ‖P‖⁻¹ ≤ 4 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hP_ge; linarith only [h]
    have hP2 : ‖evalPoly P12Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP12t_ge; linarith only [h]
    calc ‖P‖⁻¹ * ‖evalPoly P12Trunc q‖⁻¹ * ‖P - evalPoly P12Trunc q‖
        ≤ 4 * 2 * (C_tail * ‖q‖ ^ 14) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 14 := by ring
  have hqJ : q * Jfun z - evalPoly J1Poly q =
      (P - evalPoly P12Trunc q) +
      q ^ 2 * (P⁻¹ - (evalPoly P12Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q) +
      (evalPoly P12Trunc q - 2 * q + q ^ 2 * evalPoly Q11Poly q - evalPoly J1Poly q) := by
    unfold Jfun
    rw [hA, mul_inv, inv_inv]
    field_simp [hq_ne]
    ring
  rw [hqJ]
  have h1 := norm_add_le
    ((P - evalPoly P12Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P12Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q))
    (evalPoly P12Trunc q - 2 * q + q ^ 2 * evalPoly Q11Poly q - evalPoly J1Poly q)
  have h2 := norm_add_le
    ((P - evalPoly P12Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P12Trunc q)⁻¹))
    (q ^ 2 * ((evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q))
  have h3 := norm_add_le (P - evalPoly P12Trunc q) (q ^ 2 * (P⁻¹ - (evalPoly P12Trunc q)⁻¹))
  have hq2_le : ‖q ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have ht2 : ‖q ^ 2 * (P⁻¹ - (evalPoly P12Trunc q)⁻¹)‖ ≤ 8 * C_tail * ‖q‖ ^ 14 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖P⁻¹ - (evalPoly P12Trunc q)⁻¹‖
        ≤ 1 * (8 * C_tail * ‖q‖ ^ 14) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 14 := one_mul _
  have ht3 : ‖q ^ 2 * ((evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q)‖ ≤ 2 * CRinv * ‖q‖ ^ 14 := by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ 2 * ‖(evalPoly P12Trunc q)⁻¹ - evalPoly Q11Poly q‖
        ≤ ‖q‖ ^ 2 * (2 * CRinv * ‖q‖ ^ 12) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 14 := by ring
  have ht4 : ‖evalPoly P12Trunc q - 2 * q + q ^ 2 * evalPoly Q11Poly q - evalPoly J1Poly q‖ ≤
      CRJ1 * ‖q‖ ^ 14 := hCRJ1 q hq1
  have hK1_eq : K1 * ‖q‖ ^ 14 =
      C_tail * ‖q‖ ^ 14 + 8 * C_tail * ‖q‖ ^ 14 + 2 * CRinv * ‖q‖ ^ 14 + CRJ1 * ‖q‖ ^ 14 := by
    dsimp [K1]; ring
  linarith only [h1, h2, h3, hP_sub_P12t, ht2, ht3, ht4, hK1_eq]

private lemma Ffun_poly_lip {CJ1 CJ3 K1 K3 CRPhi : ℝ}
    (hCJ1_nn : 0 ≤ CJ1) (hCJ3_nn : 0 ≤ CJ3) (hK1_nn : 0 ≤ K1) (hK3_nn : 0 ≤ K3)
    (hCRPhi_nn : 0 ≤ CRPhi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q u u₀ v v₀ : ℂ), ‖q‖ ≤ 1 →
      ‖u₀‖ ≤ CJ1 → ‖v₀‖ ≤ CJ3 →
      ‖u - u₀‖ ≤ K1 * ‖q‖ ^ 13 → ‖v - v₀‖ ≤ K3 * ‖q‖ ^ 13 →
      ‖(q ^ 2 * u₀ + v₀ + 3 * q ^ 3) ^ 4 +
        8 * q ^ 2 * (u₀ * v₀) * (q ^ 2 * u₀ + v₀ + 3 * q ^ 3) ^ 2 -
        (u₀ * v₀) * (u₀ * v₀ - 4 * q ^ 4) ^ 2‖ ≤ CRPhi * ‖q‖ ^ 13 →
      ‖(q ^ 2 * u + v + 3 * q ^ 3) ^ 4 +
        8 * q ^ 2 * (u * v) * (q ^ 2 * u + v + 3 * q ^ 3) ^ 2 -
        (u * v) * (u * v - 4 * q ^ 4) ^ 2‖ ≤ M * ‖q‖ ^ 13 := by
  let BS : ℝ := CJ1 + CJ3 + 3 + K1 + K3
  let BP : ℝ := (CJ1 + K1) * (CJ3 + K3)
  let KS : ℝ := K1 + K3
  let KP : ℝ := CJ1 * K3 + (CJ3 + K3) * K1
  let M : ℝ := 4 * BS ^ 3 * KS + 8 * (KP * BS ^ 2 + BP * (2 * BS * KS)) +
    (KP * (BP + 4) ^ 2 + BP * (2 * (BP + 4) * KP)) + CRPhi
  refine ⟨M, by positivity, fun q u u₀ v v₀ hq1 hu₀_le hv₀_le hu_err13 hv_err13 hPhi_le => ?_⟩
  have hu_le : ‖u‖ ≤ CJ1 + K1 := by
    have h1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by simpa using norm_add_le u₀ (u - u₀)
    have h2 : ‖q‖ ^ 13 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
    have h3 : K1 * ‖q‖ ^ 13 ≤ K1 := mul_le_of_le_one_right hK1_nn h2
    linarith only [h1, hu₀_le, hu_err13, h3]
  have hv_le : ‖v‖ ≤ CJ3 + K3 := by
    have h1 : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by simpa using norm_add_le v₀ (v - v₀)
    have h2 : ‖q‖ ^ 13 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
    have h3 : K3 * ‖q‖ ^ 13 ≤ K3 := mul_le_of_le_one_right hK3_nn h2
    linarith only [h1, hv₀_le, hv_err13, h3]
  set S := q ^ 2 * u + v + 3 * q ^ 3
  set S₀ := q ^ 2 * u₀ + v₀ + 3 * q ^ 3
  set P := u * v
  set P₀ := u₀ * v₀
  have hq2 : ‖q ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have hq3 : ‖q ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have h3q : ‖3 * q ^ 3‖ ≤ 3 := by
    rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]; linarith only [hq3]
  have hS_le : ‖S‖ ≤ BS := by
    have h1 : ‖S‖ ≤ ‖q ^ 2 * u‖ + ‖v‖ + ‖3 * q ^ 3‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hqu : ‖q ^ 2 * u‖ ≤ CJ1 + K1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u) hq2).trans hu_le
    dsimp [BS]; linarith only [h1, hqu, hv_le, h3q]
  have hS₀_le : ‖S₀‖ ≤ BS := by
    have h1 : ‖S₀‖ ≤ ‖q ^ 2 * u₀‖ + ‖v₀‖ + ‖3 * q ^ 3‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hqu : ‖q ^ 2 * u₀‖ ≤ CJ1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u₀) hq2).trans hu₀_le
    dsimp [BS]; linarith only [h1, hqu, hv₀_le, h3q, hK1_nn, hK3_nn]
  have hS_diff : ‖S - S₀‖ ≤ KS * ‖q‖ ^ 13 := by
    have hrew : S - S₀ = q ^ 2 * (u - u₀) + (v - v₀) := by dsimp [S, S₀]; ring
    rw [hrew]
    calc ‖q ^ 2 * (u - u₀) + (v - v₀)‖
        ≤ ‖q ^ 2 * (u - u₀)‖ + ‖v - v₀‖ := norm_add_le _ _
      _ = ‖q ^ 2‖ * ‖u - u₀‖ + ‖v - v₀‖ := by rw [norm_mul]
      _ ≤ 1 * (K1 * ‖q‖ ^ 13) + K3 * ‖q‖ ^ 13 := by gcongr
      _ = KS * ‖q‖ ^ 13 := by dsimp [KS]; ring
  have hP_le : ‖P‖ ≤ BP := by dsimp [P, BP]; rw [norm_mul]; gcongr
  have hP₀_le : ‖P₀‖ ≤ BP := by
    dsimp [P₀, BP]; rw [norm_mul]
    calc ‖u₀‖ * ‖v₀‖ ≤ CJ1 * CJ3 := by gcongr
      _ ≤ (CJ1 + K1) * (CJ3 + K3) :=
          mul_le_mul (le_add_of_nonneg_right hK1_nn) (le_add_of_nonneg_right hK3_nn) hCJ3_nn (by positivity)
  have hP_diff : ‖P - P₀‖ ≤ KP * ‖q‖ ^ 13 := by
    have hrew : P - P₀ = u₀ * (v - v₀) + v * (u - u₀) := by dsimp [P, P₀]; ring
    rw [hrew]
    calc ‖u₀ * (v - v₀) + v * (u - u₀)‖
        ≤ ‖u₀ * (v - v₀)‖ + ‖v * (u - u₀)‖ := norm_add_le _ _
      _ = ‖u₀‖ * ‖v - v₀‖ + ‖v‖ * ‖u - u₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ CJ1 * (K3 * ‖q‖ ^ 13) + (CJ3 + K3) * (K1 * ‖q‖ ^ 13) := by gcongr
      _ = KP * ‖q‖ ^ 13 := by dsimp [KP]; ring
  have hS4_diff : ‖S ^ 4 - S₀ ^ 4‖ ≤ 4 * BS ^ 3 * KS * ‖q‖ ^ 13 := by
    have hrew : S ^ 4 - S₀ ^ 4 = (S - S₀) * (S ^ 3 + S ^ 2 * S₀ + S * S₀ ^ 2 + S₀ ^ 3) := by ring
    rw [hrew, norm_mul]
    have hfac : ‖S ^ 3 + S ^ 2 * S₀ + S * S₀ ^ 2 + S₀ ^ 3‖ ≤ 4 * BS ^ 3 := by
      have h1 := norm_add_le (S ^ 3 + S ^ 2 * S₀ + S * S₀ ^ 2) (S₀ ^ 3)
      have h2 := norm_add_le (S ^ 3 + S ^ 2 * S₀) (S * S₀ ^ 2)
      have h3 := norm_add_le (S ^ 3) (S ^ 2 * S₀)
      have hb1 : ‖S ^ 3‖ ≤ BS ^ 3 := by rw [norm_pow]; gcongr
      have hb2 : ‖S ^ 2 * S₀‖ ≤ BS ^ 3 := by
        rw [norm_mul, norm_pow]; calc ‖S‖ ^ 2 * ‖S₀‖ ≤ BS ^ 2 * BS := by gcongr
          _ = BS ^ 3 := by ring
      have hb3 : ‖S * S₀ ^ 2‖ ≤ BS ^ 3 := by
        rw [norm_mul, norm_pow]; calc ‖S‖ * ‖S₀‖ ^ 2 ≤ BS * BS ^ 2 := by gcongr
          _ = BS ^ 3 := by ring
      have hb4 : ‖S₀ ^ 3‖ ≤ BS ^ 3 := by rw [norm_pow]; gcongr
      linarith only [h1, h2, h3, hb1, hb2, hb3, hb4]
    calc ‖S - S₀‖ * ‖S ^ 3 + S ^ 2 * S₀ + S * S₀ ^ 2 + S₀ ^ 3‖
        ≤ (KS * ‖q‖ ^ 13) * (4 * BS ^ 3) := by gcongr
      _ = 4 * BS ^ 3 * KS * ‖q‖ ^ 13 := by ring
  have hS2_diff : ‖S ^ 2 - S₀ ^ 2‖ ≤ 2 * BS * KS * ‖q‖ ^ 13 := by
    have hrew : S ^ 2 - S₀ ^ 2 = (S - S₀) * (S + S₀) := by ring
    rw [hrew, norm_mul]
    have hfac : ‖S + S₀‖ ≤ 2 * BS := by
      calc ‖S + S₀‖ ≤ ‖S‖ + ‖S₀‖ := norm_add_le _ _
        _ ≤ BS + BS := by gcongr
        _ = 2 * BS := by ring
    calc ‖S - S₀‖ * ‖S + S₀‖ ≤ (KS * ‖q‖ ^ 13) * (2 * BS) := by gcongr
      _ = 2 * BS * KS * ‖q‖ ^ 13 := by ring
  have hmid_diff : ‖8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2‖ ≤
      8 * (KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13 := by
    have hrew : 8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2 =
        8 * q ^ 2 * ((P - P₀) * S ^ 2 + P₀ * (S ^ 2 - S₀ ^ 2)) := by ring
    rw [hrew, norm_mul, norm_mul]
    have h8q : ‖(8 : ℂ)‖ * ‖q ^ 2‖ ≤ 8 := by
      rw [show ‖(8 : ℂ)‖ = 8 by norm_num]; linarith only [hq2]
    have hin : ‖(P - P₀) * S ^ 2 + P₀ * (S ^ 2 - S₀ ^ 2)‖ ≤
        (KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13 := by
      calc ‖(P - P₀) * S ^ 2 + P₀ * (S ^ 2 - S₀ ^ 2)‖
          ≤ ‖(P - P₀) * S ^ 2‖ + ‖P₀ * (S ^ 2 - S₀ ^ 2)‖ := norm_add_le _ _
        _ = ‖P - P₀‖ * ‖S‖ ^ 2 + ‖P₀‖ * ‖S ^ 2 - S₀ ^ 2‖ := by rw [norm_mul, norm_mul, norm_pow]
        _ ≤ (KP * ‖q‖ ^ 13) * BS ^ 2 + BP * (2 * BS * KS * ‖q‖ ^ 13) := by gcongr
        _ = (KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13 := by ring
    calc ‖(8 : ℂ)‖ * ‖q ^ 2‖ * ‖(P - P₀) * S ^ 2 + P₀ * (S ^ 2 - S₀ ^ 2)‖
        ≤ 8 * ((KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13) := by gcongr
      _ = 8 * (KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13 := by ring
  have hP3_diff : ‖P * (P - 4 * q ^ 4) ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2‖ ≤
      (KP * (BP + 4) ^ 2 + BP * (2 * (BP + 4) * KP)) * ‖q‖ ^ 13 := by
    set A1 := P - 4 * q ^ 4
    set A0 := P₀ - 4 * q ^ 4
    have hq4 : ‖4 * q ^ 4‖ ≤ 4 := by
      rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have h4le : ‖q‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
      linarith only [h4le]
    have hA1 : ‖A1‖ ≤ BP + 4 := by
      calc ‖P - 4 * q ^ 4‖ ≤ ‖P‖ + ‖4 * q ^ 4‖ := norm_sub_le _ _
        _ ≤ BP + 4 := by gcongr
    have hA0 : ‖A0‖ ≤ BP + 4 := by
      calc ‖P₀ - 4 * q ^ 4‖ ≤ ‖P₀‖ + ‖4 * q ^ 4‖ := norm_sub_le _ _
        _ ≤ BP + 4 := by gcongr
    have hrew : P * A1 ^ 2 - P₀ * A0 ^ 2 = (P - P₀) * A1 ^ 2 + P₀ * ((P - P₀) * (A1 + A0)) := by
      dsimp [A1, A0]; ring
    rw [hrew]
    have hA10 : ‖A1 + A0‖ ≤ 2 * (BP + 4) := by
      calc ‖A1 + A0‖ ≤ ‖A1‖ + ‖A0‖ := norm_add_le _ _
        _ ≤ (BP + 4) + (BP + 4) := by gcongr
        _ = 2 * (BP + 4) := by ring
    calc ‖(P - P₀) * A1 ^ 2 + P₀ * ((P - P₀) * (A1 + A0))‖
        ≤ ‖(P - P₀) * A1 ^ 2‖ + ‖P₀ * ((P - P₀) * (A1 + A0))‖ := norm_add_le _ _
      _ = ‖P - P₀‖ * ‖A1‖ ^ 2 + ‖P₀‖ * (‖P - P₀‖ * ‖A1 + A0‖) := by
          rw [norm_mul (P - P₀), norm_mul P₀, norm_mul (P - P₀), norm_pow]
      _ ≤ (KP * ‖q‖ ^ 13) * (BP + 4) ^ 2 + BP * ((KP * ‖q‖ ^ 13) * (2 * (BP + 4))) := by gcongr
      _ = (KP * (BP + 4) ^ 2 + BP * (2 * (BP + 4) * KP)) * ‖q‖ ^ 13 := by ring
  have hrew : S ^ 4 + 8 * q ^ 2 * P * S ^ 2 - P * (P - 4 * q ^ 4) ^ 2 =
      (S ^ 4 - S₀ ^ 4) + (8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2) -
      (P * (P - 4 * q ^ 4) ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2) +
      (S₀ ^ 4 + 8 * q ^ 2 * P₀ * S₀ ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2) := by ring
  rw [hrew]
  have h1 := norm_add_le
    ((S ^ 4 - S₀ ^ 4) + (8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2) -
      (P * (P - 4 * q ^ 4) ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2))
    (S₀ ^ 4 + 8 * q ^ 2 * P₀ * S₀ ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2)
  have h2 := norm_sub_le
    ((S ^ 4 - S₀ ^ 4) + (8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2))
    (P * (P - 4 * q ^ 4) ^ 2 - P₀ * (P₀ - 4 * q ^ 4) ^ 2)
  have h3 := norm_add_le (S ^ 4 - S₀ ^ 4) (8 * q ^ 2 * P * S ^ 2 - 8 * q ^ 2 * P₀ * S₀ ^ 2)
  have hMeq : M * ‖q‖ ^ 13 =
      4 * BS ^ 3 * KS * ‖q‖ ^ 13 +
      8 * (KP * BS ^ 2 + BP * (2 * BS * KS)) * ‖q‖ ^ 13 +
      (KP * (BP + 4) ^ 2 + BP * (2 * (BP + 4) * KP)) * ‖q‖ ^ 13 +
      CRPhi * ‖q‖ ^ 13 := by dsimp [M]; ring
  linarith only [h1, h2, h3, hS4_diff, hmid_diff, hP3_diff, hPhi_le, hMeq]

private lemma Ffun_isZeroAtImInfty : IsZeroAtImInfty Ffun := by
  obtain ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, hJ1_err⟩ := Jfun_poly_approx
  have hJ3_approx : PolyApprox 15 (fun q => evalPoly J1Poly (q ^ 3)) J3Poly := by
    have h1 : PolyApprox 15 (fun q => evalPoly J1Poly (q ^ 3)) (substPow3 J1Poly) :=
      ⟨0, le_rfl, fun q _ => by rw [evalPoly_substPow3]; simp⟩
    exact polyApprox_congr h1 J3_match_check
  obtain ⟨CRJ3, hCRJ3_nn, hCRJ3⟩ := hJ3_approx
  obtain ⟨CRPhi, hCRPhi_nn, hCRPhi⟩ := polyApprox_Phi
  obtain ⟨CJ1, hCJ1_nn, hCJ1⟩ := evalPoly_bound J1Poly
  obtain ⟨CJ3, hCJ3_nn, hCJ3⟩ := evalPoly_bound J3Poly
  let K3 : ℝ := K1 + CRJ3
  have hK3_nn : 0 ≤ K3 := by positivity
  obtain ⟨M_err, hMerr_nn, hLip⟩ := Ffun_poly_lip hCJ1_nn hCJ3_nn hK1_nn hK3_nn hCRPhi_nn
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  let r₁ : ℝ := min r₀ (ε / (M_err + 1))
  have hr₁_pos : 0 < r₁ := by positivity
  have htend_q : Tendsto (fun z : ℍ => cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 0) := by
    simpa [Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have hev := htend_q.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hr₁_pos)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA_bound⟩ := hev
  refine ⟨A, fun z hz => ?_⟩
  have hq_r1 : ‖cexp (2 * π * I * (z : ℂ))‖ ≤ r₁ := by
    have := hA_bound z.im hz z rfl
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  let q := cexp (2 * π * I * (z : ℂ))
  have hq_r0 : ‖q‖ ≤ r₀ := hq_r1.trans (min_le_left _ _)
  have hq1 : ‖q‖ ≤ 1 := hq_r0.trans (hr₀_4.trans (by norm_num))
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq3eq : cexp (2 * π * I * ((scaleH 3 (by decide) z : ℍ) : ℂ)) = q ^ 3 := by
    simp only [q, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq3_r0 : ‖cexp (2 * π * I * ((scaleH 3 (by decide) z : ℍ) : ℂ))‖ ≤ r₀ := by
    rw [hq3eq, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg q) hq1 (by decide)).trans hq_r0
  let u := q * Jfun z
  let v := q ^ 3 * Jfun (scaleH 3 (by decide) z)
  let u₀ := evalPoly J1Poly q
  let v₀ := evalPoly J3Poly q
  have hu_err : ‖u - u₀‖ ≤ K1 * ‖q‖ ^ 14 := hJ1_err z hq_r0
  have hv_err : ‖v - v₀‖ ≤ K3 * ‖q‖ ^ 15 := by
    have h3 := hJ1_err (scaleH 3 (by decide) z) hq3_r0
    rw [hq3eq] at h3
    have hsplit : v - v₀ = (q ^ 3 * Jfun (scaleH 3 (by decide) z) - evalPoly J1Poly (q ^ 3)) +
        (evalPoly J1Poly (q ^ 3) - v₀) := by dsimp [v, v₀]; ring
    rw [hsplit]
    have hpow42 : ‖q‖ ^ 42 ≤ ‖q‖ ^ 15 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by decide)
    have h42 : K1 * ‖q ^ 3‖ ^ 14 ≤ K1 * ‖q‖ ^ 15 := by
      rw [norm_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left hpow42 hK1_nn
    have hJ3e : ‖evalPoly J1Poly (q ^ 3) - v₀‖ ≤ CRJ3 * ‖q‖ ^ 15 := hCRJ3 q hq1
    calc ‖(q ^ 3 * Jfun (scaleH 3 (by decide) z) - evalPoly J1Poly (q ^ 3)) +
            (evalPoly J1Poly (q ^ 3) - v₀)‖
        ≤ ‖q ^ 3 * Jfun (scaleH 3 (by decide) z) - evalPoly J1Poly (q ^ 3)‖ +
          ‖evalPoly J1Poly (q ^ 3) - v₀‖ := norm_add_le _ _
      _ ≤ K1 * ‖q ^ 3‖ ^ 14 + CRJ3 * ‖q‖ ^ 15 := add_le_add h3 hJ3e
      _ ≤ K1 * ‖q‖ ^ 15 + CRJ3 * ‖q‖ ^ 15 := add_le_add h42 le_rfl
      _ = K3 * ‖q‖ ^ 15 := by dsimp [K3]; ring
  have hu_err13 : ‖u - u₀‖ ≤ K1 * ‖q‖ ^ 13 :=
    hu_err.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1 (by decide)) hK1_nn)
  have hv_err13 : ‖v - v₀‖ ≤ K3 * ‖q‖ ^ 13 :=
    hv_err.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1 (by decide)) hK3_nn)
  have hPhi_le : ‖(q ^ 2 * u₀ + v₀ + 3 * q ^ 3) ^ 4 +
      8 * q ^ 2 * (u₀ * v₀) * (q ^ 2 * u₀ + v₀ + 3 * q ^ 3) ^ 2 -
      (u₀ * v₀) * (u₀ * v₀ - 4 * q ^ 4) ^ 2‖ ≤ CRPhi * ‖q‖ ^ 13 := by
    have h0 := hCRPhi q hq1
    rwa [show evalPoly [] q = 0 from rfl, sub_zero] at h0
  have htot : ‖q ^ 12 * Ffun z‖ ≤ M_err * ‖q‖ ^ 13 := by
    have hq12F : q ^ 12 * Ffun z =
        (q ^ 2 * u + v + 3 * q ^ 3) ^ 4 +
        8 * q ^ 2 * (u * v) * (q ^ 2 * u + v + 3 * q ^ 3) ^ 2 -
        (u * v) * (u * v - 4 * q ^ 4) ^ 2 := by
      unfold Ffun; dsimp [u, v]; ring
    rw [hq12F]
    exact hLip q u u₀ v v₀ hq1 (hCJ1 q hq1) (hCJ3 q hq1) hu_err13 hv_err13 hPhi_le
  rw [norm_mul, norm_pow] at htot
  have hqpos : 0 < ‖q‖ ^ 12 := pow_pos (norm_pos_iff.mpr hq_ne) 12
  have hF_le : ‖Ffun z‖ ≤ M_err * ‖q‖ := by
    have h1 : ‖q‖ ^ 12 * ‖Ffun z‖ ≤ ‖q‖ ^ 12 * (M_err * ‖q‖) := by
      calc ‖q‖ ^ 12 * ‖Ffun z‖ ≤ M_err * ‖q‖ ^ 13 := htot
        _ = ‖q‖ ^ 12 * (M_err * ‖q‖) := by ring
    exact le_of_mul_le_mul_left h1 hqpos
  calc ‖Ffun z‖ ≤ M_err * ‖q‖ := hF_le
    _ ≤ M_err * (ε / (M_err + 1)) := by gcongr; exact hq_r1.trans (min_le_right _ _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith only [hε]

/-! ### Section 6: Modular form of weight 0, constancy, vanishing, and final proof of `H3` -/

private def F_modForm : ModularForm (Gamma0 78) 0 where
  toFun := Ffun
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    ext z
    change (Ffun ∣[(0 : ℤ)] γ) z = Ffun z
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact Ffun_Gamma0_78_invariant hγ z
  holo' := mdifferentiable_Ffun
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    obtain ⟨γ₀, W, U, hγ₀, hW, hUdet, hU10, hdecomp⟩ := exists_cusp_decomp_78 g
    have hFU_bdd : IsBoundedAtImInfty (Ffun ∣[(0 : ℤ)] U) :=
      Ffun_isZeroAtImInfty.isBoundedAtImInfty.slash 0 hU10
    have heq : (Ffun ∣[(0 : ℤ)] g) = (U.det.val : ℂ) • (Ffun ∣[(0 : ℤ)] U) := by
      ext τ
      rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
        ModularForm.slash_apply]
      have hdet_abs : |(U.det.val : ℝ)| = U.det.val := abs_of_pos hUdet
      have hσ : UpperHalfPlane.σ U (Ffun (U • τ)) = Ffun (U • τ) := by
        simp only [UpperHalfPlane.σ, hUdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
      rw [hσ, hdet_abs, zero_sub, zpow_neg_one, neg_zero, zpow_zero, mul_one]
      have hsmul : g • τ = γ₀ • (W • (U • τ)) := by
        change (mapGL ℝ g) • τ = (mapGL ℝ γ₀) • (W • (U • τ))
        rw [hdecomp, mul_smul, mul_smul]
      rw [hsmul, Ffun_Gamma0_78_invariant hγ₀, hW]
      have hUne : (U.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUdet.ne'
      field_simp [hUne]
    rw [heq]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hFU_bdd ⊢
    obtain ⟨M, A, hMA⟩ := hFU_bdd
    refine ⟨‖(U.det.val : ℂ)‖ * max M 0, A, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMA z hz).trans (le_max_left M 0)) (norm_nonneg _)

private lemma Ffun_eq_zero (z : ℍ) : Ffun z = 0 := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F_modForm
  have hF_const : ∀ w : ℍ, Ffun w = c := fun w => congr_fun hc w
  have hc0 : c = 0 := by
    have ht1 : Tendsto Ffun atImInfty (𝓝 0) := Ffun_isZeroAtImInfty
    have ht2 : Tendsto Ffun atImInfty (𝓝 c) := by
      have : Ffun = Function.const ℍ c := funext hF_const
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht2 ht1
  rw [hF_const z, hc0]

/-- Unreflected tripling: evaluate the modular polynomial before applying W26. -/
theorem real_tripling {b : ℝ} (hb : 0 < b) :
    (realJ b + realJ (3*b) + 3)^4 +
    8 * (realJ b * realJ (3*b)) * (realJ b + realJ (3*b) + 3)^2 -
    (realJ b * realJ (3*b)) * (realJ b * realJ (3*b) - 4)^2 = 0 := by
  let z : ℍ := ⟨I * (b : ℂ), by simpa [Complex.mul_im] using hb⟩
  have h3 : 0 < 3*b := by positivity
  have hz : scaleH 3 (by decide) z =
      ⟨I * ((3*b : ℝ) : ℂ), by simpa [Complex.mul_im] using h3⟩ := by
    ext
    simp only [coe_scaleH, z, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have h0 := Ffun_eq_zero z
  unfold Ffun at h0
  have h1 : Jfun z = (realJ b : ℂ) := Jfun_I_mul_real hb
  rw [h1, hz, Jfun_I_mul_real h3] at h0
  apply Complex.ofReal_eq_zero.mp
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  exact h0


private theorem target_proof : OMAR1.H3 := by
  intro t
  let y : ℝ := Real.sqrt (3 / 26) * Real.exp t
  let yn : ℝ := Real.sqrt (3 / 26) * Real.exp (-t)
  have hy_pos : 0 < y := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos t)
  have hyn_pos : 0 < yn := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos (-t))
  let y3 : ℝ := y / 3
  have hy3_pos : 0 < y3 := div_pos hy_pos (by norm_num)
  let z : ℍ := ⟨I * (y3 : ℂ), by simpa [Complex.mul_im] using hy3_pos⟩
  have hz3 : scaleH 3 (by decide) z = ⟨I * (y : ℂ), by simpa [Complex.mul_im] using hy_pos⟩ := by
    ext
    simp only [coe_scaleH, z, y3, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hW26_z : W26 • z = ⟨I * (yn : ℂ), by simpa [Complex.mul_im] using hyn_pos⟩ := by
    ext
    rw [W26, coe_mkGLPos_smul]
    simp only [z, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, zero_mul, zero_add, add_zero]
    have hprod : 26 * y3 * yn = 1 := by
      dsimp [y3, y, yn]
      have hsq : Real.sqrt (3 / 26) * Real.sqrt (3 / 26) = 3 / 26 :=
        Real.mul_self_sqrt (by norm_num)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 26 * (Real.sqrt (3 / 26) * Real.exp t / 3) * (Real.sqrt (3 / 26) * Real.exp (-t))
          = (26 / 3) * (Real.sqrt (3 / 26) * Real.sqrt (3 / 26)) * (Real.exp t * Real.exp (-t)) := by
            ring
        _ = (26 / 3) * (3 / 26) * 1 := by rw [hsq, hexp]
        _ = 1 := by norm_num
    have hprodC : (26 : ℂ) * (y3 : ℂ) * (yn : ℂ) = 1 := by
      have := congr_arg ((↑) : ℝ → ℂ) hprod
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] using this
    have hden : (26 : ℂ) * (I * (y3 : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy3_pos.ne'))
    rw [div_eq_iff hden]
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -((26 : ℂ) * (y3 : ℂ) * (yn : ℂ)) * hI2 + hprodC
  have hJ_pos : Jfun (scaleH 3 (by decide) z) = (realJ y : ℂ) := by
    rw [hz3]; exact Jfun_I_mul_real hy_pos
  have hJ_neg : Jfun z = (realJ yn : ℂ) := by
    rw [← Jfun_W26 z, hW26_z]; exact Jfun_I_mul_real hyn_pos
  have hF0 := Ffun_eq_zero z
  unfold Ffun at hF0
  rw [hJ_pos, hJ_neg] at hF0
  have hcast :
      (((realJ y + realJ yn + 3) ^ 4 +
        8 * (realJ y * realJ yn) * (realJ y + realJ yn + 3) ^ 2 -
        (realJ y * realJ yn) * (realJ y * realJ yn - 4) ^ 2 : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination hF0
  have hreal : (realJ y + realJ yn + 3) ^ 4 +
      8 * (realJ y * realJ yn) * (realJ y + realJ yn + 3) ^ 2 -
      (realJ y * realJ yn) * (realJ y * realJ yn - 4) ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  exact hreal

end
end Mo492147R1H3Proof
end

namespace OMAR1H2R1
theorem triple {s : ℝ} (hs : 0 < s) :
    (J s + J (3*s) + 3)^4 +
    8 * (J s * J (3*s)) * (J s + J (3*s) + 3)^2 -
    (J s * J (3*s)) * (J s * J (3*s) - 4)^2 = 0 := by
  have h := Mo492147R1H3Proof.real_tripling
    (show 0 < s / (2 * Real.pi) by positivity)
  have he (b : ℝ) : Mo492147R1H3Proof.realJ b = J (2 * Real.pi * b) :=
    originalJ_eq b
  simp only [he] at h
  rw [show 2 * Real.pi * (s / (2 * Real.pi)) = s by field_simp [Real.pi_ne_zero],
      show 2 * Real.pi * (3 * (s / (2 * Real.pi))) = 3 * s by field_simp [Real.pi_ne_zero]] at h
  exact h
end OMAR1H2R1
namespace OMAR1H2R1
open SunTrip Filter Set
open scoped Topology Real
noncomputable section

theorem slope_sum_zero : Tendsto (fun s => ∑' n, slope n s) atTop (𝓝 0) := by
  have h0 (n : ℕ) : Tendsto (fun s => slope n s) atTop (𝓝 0) := by
    have hp : Tendsto (p n) atTop (𝓝 0) := by
      simpa [p] using! Real.tendsto_exp_neg_atTop_nhds_zero.pow (n+1)
    by_cases h : 13 ∣ n+1
    · simp [slope,h]
    · simp only [slope, if_neg h]
      simpa using! (hp.const_mul (-2 * ((n+1 : ℕ) : ℝ))).div (hp.const_add 1) (by norm_num)
  have ht := tendsto_tsum_of_dominated_convergence (f := fun s n => slope n s)
    (g := fun _ => 0) (𝓕 := atTop) (majorant_summable 1 (by norm_num : (0:ℝ) < 1)) h0
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs using fun n => norm_slope_le n hs)
  simpa using ht

theorem grow_A : Tendsto A atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_exp_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [A_exp hs]
  apply Real.exp_le_exp.mpr
  apply le_add_of_nonneg_right
  apply tsum_nonneg
  intro n
  rw [← factor_log]
  exact Real.log_nonneg (factor_one_le n s)

theorem grow_J : Tendsto J atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), grow_A.eventually (eventually_ge_atTop (b+2))]
    with s hs h2
  have h := four_le_A hs
  unfold J
  linarith [one_div_pos.mpr (show 0 < A s by linarith)]

theorem J_ratio : Tendsto (fun s => deriv J s / J s) atTop (𝓝 1) := by
  have ht : Tendsto (fun s => 1/(A s)) atTop (𝓝 0) := by
    simpa only [one_div] using! grow_A.inv_tendsto_atTop
  have hq := ((ht.const_add 1).div (ht.const_sub 1) (by norm_num)).mul (slope_sum_zero.const_add 1)
  norm_num at hq
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have h4 := four_le_A hs
  have ha : 0 < A s := by linarith
  have hb : 0 < 1-1/A s := by
    have h' : 1 / A s < 1 := (div_lt_one ha).mpr (by linarith)
    linarith
  have hj := two_lt_J hs
  rw [(J_deriv hs).deriv]
  unfold J at *
  have hpos : 0 < A s - 2 + 1 / A s := by linarith
  simp only [one_div] at *
  rw [div_mul_eq_mul_div]
  apply (div_eq_div_iff hb.ne' hpos.ne').mpr
  field_simp
  ring

theorem growing_tail {s : ℝ} (hs : 0 < s)
    (hb : 1 < 26 * (s/(2*Real.pi))^2) (hj : 8 < J s) :
    ∃ r : ℝ, 0 < r ∧ r < s ∧ ∀ t ≥ r, 8 < J t ∧ 0 < deriv J t ∧
      HasDerivAt J (deriv J t) t ∧ J t < J (3*t) := by
  have hl := lambert_strict hs hb hj
  have hnear : ∀ᶠ r in 𝓝[<] s, 0 < r ∧ 8 < J r ∧ 0 < 1 + ∑' n, slope n r := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (lt_mem_nhds hs).and (((J_deriv hs).continuousAt.eventually
      (lt_mem_nhds hj)).and (((slopeSeries_deriv hs).continuousAt.const_add 1).eventually
      (lt_mem_nhds hl)))
  obtain ⟨r,⟨hr,hrj,hrl⟩,hrs⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hd (t : ℝ) (ht : r ≤ t) : 0 < deriv J t := by
    have ht' := hr.trans_le ht
    have hA := four_le_A ht'
    have hi : 1/A t ≤ 1 := (div_le_one (by linarith : 0 < A t)).mpr (by linarith)
    have hm := slope_sum_mono (show r ∈ Ioi (0:ℝ) from hr)
      (show t ∈ Ioi (0:ℝ) from ht') ht
    rw [(J_deriv ht').deriv]
    exact mul_pos (by linarith) (by linarith)
  have hm : StrictMonoOn J (Ici r) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t ht => (J_deriv (hr.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (interior_subset ht))
  refine ⟨r,hr,hrs,?_⟩
  intro t ht
  have hh := hr.trans_le ht
  refine ⟨hrj.trans_le (hm.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht), hd t ht,
    (J_deriv hh).differentiableAt.hasDerivAt, hm (mem_Ici.mpr ht) ?_ ?_⟩
  · exact mem_Ici.mpr (show r ≤ 3*t by linarith)
  · linarith

/-- The real tripling equation determines the logarithmic derivative from its limit. -/
theorem from_period
    (ht : ∀ s : ℝ, 0 < s → third (J s) (J (3*s)) = 0)
    (hp : ∃ b c, PeriodODE period b c)
    (ha : Tendsto (fun j => period j / j) atTop (𝓝 1)) :
    OMAR1.H2 := by
  obtain ⟨b,c,hp⟩ := hp
  apply reduce_to_squared_identity
  intro s hs hb hj
  obtain ⟨r,hr,hrs,hd⟩ := growing_tail hs hb hj
  let g (x : ℝ) := deriv J x / period (J x)
  have hg : Tendsto g atTop (𝓝 1) := by
    have h := J_ratio.div (ha.comp grow_J) (by norm_num)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change deriv J x / J x / (period (J x)/J x) = _
    unfold g
    rw [div_div_div_cancel_right₀ (by linarith [two_lt_J hx] : J x ≠ 0)]
  obtain ⟨t,l,hpair⟩ := regular_of_third (X := J) (Y := fun z => J (3*z)) (r := r) (by
    intro x hx
    obtain ⟨h1,h2,h3,h4⟩ := hd x hx.le
    obtain ⟨_,hd3,he3,_⟩ := hd (3*x) (by linarith)
    exact ⟨h1,h4,ht x (by linarith),_,_,h2,mul_pos hd3 (by norm_num : (0:ℝ) < 3*1),
      h3,he3.comp x ((hasDerivAt_id' x).const_mul 3)⟩)
  have eq := normalize_pair hrs hs hp hg (fun _ _ => rfl) hpair hr.le
  unfold g at eq
  have hjp := (hp _ hj).1
  have he := (div_eq_one_iff_eq hjp.ne').mp eq
  rw [(J_deriv hs).deriv] at he
  have hrn := radicand_nonneg hj
  have hd' : 0 < J s + 2 := by linarith
  rw [he, period, mul_right_comm, div_mul_cancel₀ _ hd'.ne', mul_pow, Real.sq_sqrt hrn]

end
end OMAR1H2R1

namespace SunAverage
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Real

def closedRegular (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ Set.Icc (0:ℝ) (1/8), ∀ p : ℝ × ℝ,
    ContinuousAt (fun w : ℝ × ℝ × ℝ => f w.1 w.2) (z,p)

theorem av_at_zero {f : ℝ → ℝ × ℝ → ℝ} (hf : closedRegular f) :
    Tendsto (av f) (𝓝[>] 0) (𝓝 (av f 0)) := by
  have hc : ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2)
      (Icc (0:ℝ) (1/8) ×ˢ box) := fun w hw => (hf w.1 hw.1 w.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod box_compact).exists_bound_of_continuousOn hc
  have hn : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Icc (0:ℝ) (1/8) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with z h1 h2 using ⟨le_of_lt h1,le_of_lt h2⟩
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [hn] with z hz
    apply Continuous.aestronglyMeasurable
    exact continuous_iff_continuousAt.mpr fun p =>
      (hf z hz p).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  · exact hn.mono fun z hz => ae_box.mono fun p hp => hC (z,p) ⟨hz,hp⟩
  · exact integrable_const _
  · apply Eventually.of_forall
    intro p
    have h0 : ContinuousAt (fun z => f z p) 0 :=
      (hf 0 (by constructor <;> norm_num) p).tendsto.comp
        (show Tendsto (fun z => (z,p)) (𝓝 (0:ℝ)) (𝓝 (0,p)) from
          tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact h0.continuousWithinAt

theorem fzero : av ker 0 = 1 := by
  have h : F 0 = 1 := by
    unfold F
    rw [tsum_eq_single 0 (by intro i hi; simp [zero_pow hi])]
    norm_num [OMA.S_mo_492147.a]
  rw [av, ← average_formula le_rfl (by norm_num), h]; norm_num [W]

theorem closed0 : closedRegular ker := by
  intro z hz p
  exact (show Continuous (fun w : ℝ × ℝ × ℝ => W w.1) by unfold W; fun_prop).continuousAt.div
    cs.sqrt.continuousAt (Real.sqrt_pos.mpr (S_pos hz.1 hz.2 p)).ne'

theorem avlim : Tendsto (av ker) (𝓝[>] 0) (𝓝 1) := by
  simpa only [fzero] using av_at_zero closed0

theorem Drev {j : ℝ} (hj : 0 < j) :
    D (1/j) = SunTrip.R j / j^4 := by
  unfold D SunTrip.R
  field_simp; ring

theorem Dpos {z : ℝ} (hz : valid z) : 0 < D z := by
  have hx : (8:ℝ) < 1/z := by apply (lt_div_iff₀ hz.1).mpr; linarith [hz.2]
  have h := Drev (show 0 < 1/z by linarith)
  rw [one_div_one_div] at h
  rw [h]
  exact div_pos (SunTrip.Rpos hx) (by have := hz.1; positivity)

def normalized (j : ℝ) := j * (√(D (1/j)) * av ker (1/j))

theorem leading : Tendsto (fun j => normalized j / j) atTop (𝓝 1) := by
  have ht : Tendsto (fun j : ℝ => 1/j) atTop (𝓝[>] (0:ℝ)) := by
    simpa only [one_div] using! (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hd : Tendsto (fun z => √(D z)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun z => √(D z)) := by unfold D; fun_prop
    simpa [D] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h := (hd.mul avlim).comp ht
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with j hj
  simp only [Function.comp_apply, normalized, mul_div_cancel_left₀ _ hj.ne']

end
end SunAverage

namespace SunAverage
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Real

theorem closed1 : closedRegular ker1 := by
  intro z hz p
  unfold ker1 k1
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    simp only [Y1, S1, A0, A1, S, W, u, v]
    fun_prop
  · exact continuousAt_const.mul (cs.sqrt.continuousAt.pow _)
  · dsimp only
    have hp := S_pos hz.1 hz.2 p
    positivity
theorem closed2 : closedRegular ker2 := by
  intro z hz p
  unfold ker2 k2
  apply ContinuousAt.div
  · apply Continuous.continuousAt
    simp only [Y2, S2, S1, A0, A1, A2, S, W, u, v]
    fun_prop
  · exact continuousAt_const.mul (cs.sqrt.continuousAt.pow _)
  · dsimp only
    have hp := S_pos hz.1 hz.2 p
    positivity


def invariant (z : ℝ) :=
  D z * (2*av ker z*(z*av ker1 z+z^2*av ker2 z) - (z*av ker1 z)^2)
    + thD z*av ker z*(z*av ker1 z) + B z * (av ker z)^2

theorem derivativeD (z : ℝ) :
    HasDerivAt D (2-46*z-228*z^2-256*z^3) z := by
  have h := hasDerivAt_id' z
  convert! (((((h.const_mul 2).const_add 1).sub ((h.pow 2).const_mul 23)).sub
    ((h.pow 3).const_mul 76)).sub ((h.pow 4).const_mul 64)) using 1; try rfl
  ring

theorem derivativeThD (z : ℝ) :
    HasDerivAt thD (2-92*z-684*z^2-1024*z^3) z := by
  have h := hasDerivAt_id' z
  convert! ((((h.const_mul 2).sub ((h.pow 2).const_mul 46)).sub
    ((h.pow 3).const_mul 228)).sub ((h.pow 4).const_mul 256)) using 1; try rfl
  ring

theorem derivativeB (z : ℝ) :
    HasDerivAt B (2-62*z-588*z^2-1008*z^3) z := by
  have h := hasDerivAt_id' z
  convert! ((((h.const_mul 2).sub ((h.pow 2).const_mul 31)).sub
    ((h.pow 3).const_mul 196)).sub ((h.pow 4).const_mul 252)) using 1; try rfl
  ring

set_option maxHeartbeats 1200000 in
theorem invariant_flat {z : ℝ} (hz : valid z) : HasDerivAt invariant 0 z := by
  have h := hasDerivAt_id' z
  have hf := av_d1 hz
  have hg := av_d2 hz
  have hh := av_d3 hz
  have h1 := h.mul hg
  have h2 := h1.add ((h.pow 2).mul hh)
  have hi := (((derivativeD z).mul (((hf.const_mul 2).mul h2).sub
    (h1.pow 2))).add (((derivativeThD z).mul hf).mul h1)).add
    ((derivativeB z).mul (hf.pow 2))
  convert! hi using 1; try rfl
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  apply mul_left_cancel₀ hz.1.ne'
  have ho := op_av hz
  unfold op thD th2D thB at ho
  unfold thD
  linear_combination -2 * av ker z * ho

theorem invariant_lim : Tendsto invariant (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf := avlim
  have hg := av_at_zero closed1
  have hh := av_at_zero closed2
  have hd := (show Continuous D by unfold D; fun_prop).continuousWithinAt
    (x := 0) (s := Ioi 0)
  have ht := (show Continuous thD by unfold thD; fun_prop).continuousWithinAt
    (x := 0) (s := Ioi 0)
  have hb := (show Continuous B by unfold B; fun_prop).continuousWithinAt
    (x := 0) (s := Ioi 0)
  have h1 := hz.mul hg
  have h2 := h1.add ((hz.pow 2).mul hh)
  have h := ((hd.tendsto.mul (((hf.const_mul 2).mul h2).sub (h1.pow 2))).add
    ((ht.tendsto.mul hf).mul h1)).add (hb.tendsto.mul (hf.pow 2))
  simpa [B, thD] using! h

theorem first_integral {z : ℝ} (hz : valid z) : invariant z = 0 := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), invariant t = invariant z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with t ht ha
    apply isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo (0:ℝ) (1/8)).isPreconnected _ _ (show t ∈ Ioo (0:ℝ) (1/8) from ⟨ht,ha⟩)
        (show z ∈ Ioo (0:ℝ) (1/8) from hz)
    · exact fun y hy => (invariant_flat hy).differentiableAt.differentiableWithinAt
    · exact fun y hy => (invariant_flat hy).deriv
  have hh : Tendsto invariant (𝓝[>] (0:ℝ)) (𝓝 (invariant z)) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hh invariant_lim

theorem potential_certificate {j : ℝ} (hj : 8 < j) :
    let z := 1/j
    4*z^8*SunTrip.V j = 4*D z^2+4*B z*D z-4*D z*th2D z+3*thD z^2 := by
  have hj0 : 0 < j := by linarith
  dsimp only
  unfold SunTrip.V D B thD th2D
  field_simp
  ring

theorem positive_av {z : ℝ} (hz : valid z) : 0 < av ker z := by
  have hker (p : ℝ × ℝ) : 0 < ker z p := by
    exact div_pos (by unfold W; linarith [hz.1])
      (Real.sqrt_pos.mpr (S_pos hz.1.le hz.2.le p))
  have ht : 0 < tor Set.univ := by
    apply pos_of_ne_zero
    intro hzero
    have hem : tor = 0 := by
      ext s _
      have h : tor s ≤ tor Set.univ := measure_mono (Set.subset_univ s)
      rw [hzero] at h
      exact le_antisymm h bot_le
    have h := fzero
    simp [av, hem] at h
  apply div_pos _ (show 0 < area by unfold area; positivity)
  apply (integral_pos_iff_support_of_nonneg (fun p => (hker p).le)
    (int_cont (regular_slice reg0 hz))).mpr
  have hs : Function.support (ker z) = Set.univ :=
    Set.eq_univ_of_forall fun p => (hker p).ne'
  rw [hs]; exact ht

theorem positive_norm {j : ℝ} (hj : 8 < j) : 0 < normalized j := by
  have hj0 : 0 < j := by linarith
  have hz : valid (1/j) := ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) hj⟩
  exact mul_pos hj0 (mul_pos (Real.sqrt_pos.mpr (Dpos hz)) (positive_av hz))

end
end SunAverage

namespace OMAR1H2R1
open SunAverage SunTrip Filter Set
open scoped Topology Real
noncomputable section

theorem match_period {j : ℝ} (hj : 8 < j) : period j = normalized j := by
  have hj0 : 0 < j := by linarith
  have hz : 0 < 1/j := by positivity
  have hu : 1/j < 1/8 := one_div_lt_one_div_of_lt (by norm_num) hj
  have hF : F (1/j) = periodSeries j := by
    unfold F periodSeries
    refine tsum_congr fun n => ?_
    have h : 1/j / (1+2*(1/j)) = 1/(j+2) := by
      field_simp
    rw [h, div_pow, one_pow, mul_one_div]
  have ha : av ker (1/j) = periodSeries j / W (1/j) := by
    rw [av, ← average_formula hz.le hu.le, hF]
  have he : Real.sqrt (D (1/j)) = Real.sqrt (radicand j) / j^2 := by
    rw [Drev hj0, Real.sqrt_div (Rpos hj).le, show 4 = 2*2 by norm_num, pow_mul,
      Real.sqrt_sq (sq_nonneg _)]
    rfl
  rw [normalized, he, ha, period, W]
  field_simp

theorem conditional_on_P (hP : ∃ b c, PeriodODE period b c) :
    OMAR1.H2 := by
  refine from_period (fun _ hs => triple hs) hP ?_
  apply leading.congr'
  filter_upwards [eventually_gt_atTop (8:ℝ)] with j hj
  rw [match_period hj]

end
end OMAR1H2R1

namespace SunAverage
open SunTrip
noncomputable section
open scoped Real


/-- H, θH and θ²H for H = √D f, with θ = z d/dz. -/
def gauge0 (f : ℝ → ℝ) (z : ℝ) := √(D z) * f z

def gauge1 (f g : ℝ → ℝ) (z : ℝ) :=
  thD z / (2 * √(D z)) * f z + √(D z) * (z * g z)

def gauge2 (f g h : ℝ → ℝ) (z : ℝ) :=
  (th2D z / (2 * √(D z)) - thD z ^ 2 / (4 * √(D z) ^ 3)) * f z +
    thD z / √(D z) * (z * g z) + √(D z) * (z * g z + z ^ 2 * h z)

set_option maxHeartbeats 1200000 in
theorem gauge_derivatives {f g h : ℝ → ℝ} {z : ℝ} (hz : valid z)
    (hd : 0 < D z) (hf : HasDerivAt f (g z) z) (hg : HasDerivAt g (h z) z) :
    HasDerivAt (gauge0 f) (gauge1 f g z / z) z ∧
    HasDerivAt (gauge1 f g) (gauge2 f g h z / z) z := by
  have hz0 := hz.1.ne'
  have hs := (Real.sqrt_pos.mpr hd).ne'
  have hd1 : HasDerivAt D (thD z / z) z := by
    convert! derivativeD z using 1
    unfold thD
    field_simp
  have hd2 : HasDerivAt thD (th2D z / z) z := by
    convert! derivativeThD z using 1
    unfold th2D
    field_simp
  have hs1 := hd1.sqrt hd.ne'
  have hq := hd2.div (hs1.const_mul 2)
    (by change (2:ℝ) * √(D z) ≠ 0; positivity)
  constructor
  · convert! hs1.mul hf using 1; try rfl
    simp only [gauge1]
    field_simp
  · convert! (hq.mul hf).add (hs1.mul ((hasDerivAt_id' z).mul hg)) using 1; try rfl
    simp only [gauge2, Pi.mul_apply, Pi.div_apply]
    field_simp; ring

theorem reciprocal_derivatives {f g h : ℝ → ℝ} {j : ℝ} (hj : 8 < j)
    (h0 : HasDerivAt (gauge0 f) (gauge1 f g (1/j) / (1/j)) (1/j))
    (h1 : HasDerivAt (gauge1 f g) (gauge2 f g h (1/j) / (1/j)) (1/j)) :
    HasDerivAt (fun x => x * gauge0 f (1/x))
      (gauge0 f (1/j) - gauge1 f g (1/j)) j ∧
    HasDerivAt (fun x => gauge0 f (1/x) - gauge1 f g (1/x))
      ((gauge2 f g h (1/j) - gauge1 f g (1/j)) / j) j := by
  have hj0 : 0 < j := by linarith
  have hi : HasDerivAt (fun x : ℝ => 1/x) (-(1/j^2)) j := by
    convert! (hasDerivAt_const j (1:ℝ)).div (hasDerivAt_id' j) hj0.ne' using 1; try rfl
    ring
  constructor
  · convert! (hasDerivAt_id' j).mul (h0.comp j hi) using 1; try rfl
    simp only [Function.comp_apply]
    field_simp; ring
  · convert! (h0.comp j hi).sub (h1.comp j hi) using 1; try rfl
    field_simp; ring


/-- The potential after multiplication by j². -/
theorem scaled_potential {j : ℝ} (hj : 8 < j) :
    let z := 1/j
    potential j * j ^ 2 = (4*D z^2 + 4*B z*D z - 4*D z*th2D z + 3*thD z^2) / (4*D z^2) := by
  have hj0 : 0 < j := by linarith
  have hr := (Rpos hj).ne'
  dsimp only
  rw [← potential_certificate hj, Drev hj0, potential]
  field_simp

set_option maxHeartbeats 1000000 in
theorem gauge_identity (x y u s t w b : ℝ) (hs : 0 < s) :
    let a := s*x
    let p := t/(2*s)*x + s*y
    let q := (w/(2*s)-t^2/(4*s^3))*x + t/s*y + s*u
    2*a*(q-p) - (a-p)^2 + ((4*(s^2)^2+4*b*s^2-4*s^2*w+3*t^2)/(4*(s^2)^2))*a^2 =
      s^2*(2*x*u-y^2) + t*x*y + b*x^2 := by
  dsimp only
  field_simp
  ring

theorem change_of_variable :
  ∀ f g h : ℝ → ℝ,
    (∀ z, valid z → HasDerivAt f (g z) z ∧ HasDerivAt g (h z) z) →
    (∀ z, valid z → D z * (2*f z*(z*g z+z^2*h z) - (z*g z)^2)
      + thD z*f z*(z*g z) + B z * (f z)^2 = 0) →
    (∀ z, valid z → 0 < D z) →
    let a := fun j => j * (√(D (1/j)) * f (1/j))
    ∃ b c : ℝ → ℝ, ∀ j > 8,
      HasDerivAt a (b j) j ∧ HasDerivAt b (c j) j ∧
      2*a j*c j-(b j)^2+potential j*(a j)^2 = 0 := by
  intro f g h hf hi hd
  refine ⟨fun j => gauge0 f (1/j) - gauge1 f g (1/j),
    fun j => (gauge2 f g h (1/j) - gauge1 f g (1/j)) / j, ?_⟩
  intro j hj
  have hj0 : 0 < j := by linarith
  let z := 1/j
  have hz : valid z := ⟨by unfold z; positivity, one_div_lt_one_div_of_lt (by norm_num) hj⟩
  obtain ⟨d0,d1⟩ := gauge_derivatives hz (hd z hz) (hf z hz).1 (hf z hz).2
  obtain ⟨ha,hb⟩ := reciprocal_derivatives hj d0 d1
  refine ⟨ha,hb,?_⟩
  change 2*(j*gauge0 f z)*((gauge2 f g h z-gauge1 f g z)/j) -
    (gauge0 f z-gauge1 f g z)^2 + potential j*(j*gauge0 f z)^2 = 0
  rw [show 2*(j*gauge0 f z)*((gauge2 f g h z-gauge1 f g z)/j) =
      2*gauge0 f z*(gauge2 f g h z-gauge1 f g z) by field_simp,
    mul_pow j, ← mul_assoc (potential j), scaled_potential hj]
  have H := gauge_identity (f z) (z*g z) (z*g z + z^2*h z)
    (√(D z)) (thD z) (th2D z) (B z) (Real.sqrt_pos.mpr (hd z hz))
  dsimp only at H
  rw [Real.sq_sqrt (hd z hz).le] at H
  exact H.trans (hi z hz)


theorem period_of_change : ∃ b c, PeriodODE normalized b c := by
  obtain ⟨b,c,H⟩ := change_of_variable (av ker) (av ker1) (av ker2)
    (fun _ hz => ⟨av_d1 hz,av_d2 hz⟩)
    (fun _ hz => first_integral hz)
    (fun _ hz => Dpos hz)
  exact ⟨b,c,fun j hj => ⟨positive_norm hj,H j hj⟩⟩

end
end SunAverage

namespace OMAR1H2R1
open SunAverage SunTrip Filter Set
open scoped Topology Real

theorem derivative_formula : OMAR1.H2 := by
  obtain ⟨b,c,h⟩ := period_of_change
  apply conditional_on_P
  refine ⟨b,c,?_⟩
  intro j hj
  obtain ⟨h1,h2,h3,h4⟩ := h _ hj
  have he : period =ᶠ[𝓝 j] normalized := by
    filter_upwards [Ioi_mem_nhds hj] with x hx using match_period hx
  refine ⟨?_, h2.congr_of_eventuallyEq he, h3, ?_⟩
  · rw [match_period hj]; exact h1
  · rw [match_period hj]; exact h4

end OMAR1H2R1

theorem OMAR1.h2_proof : OMAR1.H2 :=
  OMAR1H2R1.derivative_formula

end

section

-- Proof of mo-492147.R1.H3 (degree-5 modular equation for the level-26 eta quotient)

open Complex Function ModularGroup ModularForm Matrix.SpecialLinearGroup
  CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups ModularForm Manifold

namespace Mo492147R1H4Proof

noncomputable section

/-! ### Section 1: Complex level-26 eta quotient, holomorphicity, and real-axis match -/

private def scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) : ℍ :=
  ⟨(k : ℂ) * (z : ℂ), by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [Complex.mul_im] using mul_pos hk' z.im_pos⟩

@[simp]
private lemma coe_scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) :
    ((scaleH k hk z : ℍ) : ℂ) = (k : ℂ) * (z : ℂ) := rfl

private lemma scaleH_comp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (z : ℍ) :
    scaleH a ha (scaleH b hb z) = scaleH (a * b) (Nat.mul_pos ha hb) z := by
  ext
  simp [coe_scaleH, Nat.cast_mul, mul_assoc]

private def eta2 (z : ℍ) : ℂ := ModularForm.eta z ^ 2

private lemma eta2_ne_zero (z : ℍ) : eta2 z ≠ 0 :=
  pow_ne_zero 2 (ModularForm.eta_ne_zero z.2)

private def Afun (z : ℍ) : ℂ :=
  eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z) /
    (eta2 z * eta2 (scaleH 26 (by decide) z))

private lemma Afun_ne_zero (z : ℍ) : Afun z ≠ 0 :=
  div_ne_zero (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))
    (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))

private def Jfun (z : ℍ) : ℂ := Afun z - 2 + (Afun z)⁻¹

private def Ffun (z : ℍ) : ℂ :=
  let s := Jfun z + Jfun (scaleH 5 (by decide) z)
  let p := Jfun z * Jfun (scaleH 5 (by decide) z)
  s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
    - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
    + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
    + 540 * p ^ 2 - 196 * p

private lemma differentiableAt_eta2_scale (k : ℕ) (hk : 0 < k) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((k : ℂ) * w) ^ 2) z := by
  have hkz : (k : ℂ) * z ∈ upperHalfPlaneSet := by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos hk' hz
  have h1 : DifferentiableAt ℂ ModularForm.eta ((k : ℂ) * z) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hkz
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (k : ℂ) * w) z :=
    differentiableAt_const _ |>.mul differentiableAt_id
  exact (h1.comp z h2).pow 2

private lemma mdifferentiable_Afun : MDiff Afun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun w =>
    ModularForm.eta (2 * w) ^ 2 * ModularForm.eta (13 * w) ^ 2 /
      (ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2)
  have hEq : upperHalfPlaneSet.EqOn (Afun ∘ ofComplex) g := by
    intro w hw
    simp [g, Afun, eta2, ofComplex_apply_of_im_pos hw, coe_scaleH]
  refine DifferentiableOn.congr (fun w hw => ?_) hEq
  refine DifferentiableAt.differentiableWithinAt ?_
  have h2 := differentiableAt_eta2_scale 2 (by decide) hw
  have h13 := differentiableAt_eta2_scale 13 (by decide) hw
  have h1 : DifferentiableAt ℂ (fun x : ℂ => ModularForm.eta x ^ 2) w :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 2
  have h26 := differentiableAt_eta2_scale 26 (by decide) hw
  have hden : ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2 ≠ 0 := by
    have h26w : (26 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 26) hw
    exact mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero hw))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero h26w))
  exact (h2.fun_mul h13).fun_div (h1.fun_mul h26) hden

private lemma mdifferentiable_Jfun : MDiff Jfun := by
  have hinv : MDiff (fun z : ℍ => (Afun z)⁻¹) := by
    have hA := mdifferentiable_Afun
    rw [UpperHalfPlane.mdifferentiable_iff] at hA ⊢
    intro z hz
    exact (hA z hz).inv (Afun_ne_zero _)
  exact (mdifferentiable_Afun.sub mdifferentiable_const).add hinv

private lemma mdifferentiable_Jfun_scale5 : MDiff (fun z : ℍ => Jfun (scaleH 5 (by decide) z)) := by
  have hJ := mdifferentiable_Jfun
  rw [UpperHalfPlane.mdifferentiable_iff] at hJ ⊢
  intro z hz
  have h5z : (5 : ℂ) * z ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hz
  have hcomp : DifferentiableAt ℂ ((Jfun ∘ ofComplex) ∘ (fun w : ℂ => (5 : ℂ) * w)) z :=
    (hJ.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h5z)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)
  refine hcomp.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    have h5w : (5 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hw
    have heq : scaleH 5 (by decide) (ofComplex w) = ofComplex ((5 : ℂ) * w) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h5w]
    simp [Function.comp_def, heq]
  · have heq : scaleH 5 (by decide) (ofComplex z) = ofComplex ((5 : ℂ) * z) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos h5z]
    simp [Function.comp_def, heq]

private lemma mdifferentiable_Ffun : MDiff Ffun := by
  have h1 := mdifferentiable_Jfun
  have h5 := mdifferentiable_Jfun_scale5
  have hs : MDiff (fun z : ℍ => Jfun z + Jfun (scaleH 5 (by decide) z)) := h1.add h5
  have hp : MDiff (fun z : ℍ => Jfun z * Jfun (scaleH 5 (by decide) z)) := h1.mul h5
  have c : ∀ k : ℂ, MDiff (fun _ : ℍ => k) := fun _ => mdifferentiable_const
  have t1 := hs.pow 6
  have t2 := (c 20).mul (hs.pow 5)
  have t3 := ((c 36).mul (hs.pow 4)).mul hp
  have t4 := (c 150).mul (hs.pow 4)
  have t5 := ((c 20).mul (hs.pow 3)).mul (hp.pow 2)
  have t6 := ((c 520).mul (hs.pow 3)).mul hp
  have t7 := (c 500).mul (hs.pow 3)
  have t8 := ((c 20).mul (hs.pow 2)).mul (hp.pow 3)
  have t9 := ((c 924).mul (hs.pow 2)).mul (hp.pow 2)
  have t10 := ((c 1880).mul (hs.pow 2)).mul hp
  have t11 := (c 625).mul (hs.pow 2)
  have t12 := ((c 520).mul hs).mul (hp.pow 3)
  have t13 := ((c 1380).mul hs).mul (hp.pow 2)
  have t14 := ((c 680).mul hs).mul hp
  have t15 := hp.pow 5
  have t16 := (c 90).mul (hp.pow 4)
  have t17 := (c 397).mul (hp.pow 3)
  have t18 := (c 540).mul (hp.pow 2)
  have t19 := (c 196).mul hp
  exact ((((((((((((((((((t1.sub t2).sub t3).add t4).add t5).add t6).sub t7).add t8).add t9).sub t10).add t11).add t12).sub t13).add t14).sub t15).add t16).sub t17).add t18).sub t19)

/-! Infinite product formula for `Afun z` in terms of `q = cexp (2 * π * I * z)` -/

private lemma multipliable_one_add_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1 + q ^ (n + 1) := by
  apply multipliable_one_add_of_summable (f := fun n => q ^ (n + 1))
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

private lemma tprod_one_sub_sq_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) / (∏' n : ℕ, (1 - q ^ (n + 1))) =
      ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  have hm1 := ModularForm.multipliable_one_sub_pow hq
  have hm2 := ModularForm.multipliable_one_sub_pow hq2
  have hma := multipliable_one_add_pow hq
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => -q ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h
      have h2 : ‖q ^ (n + 1)‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  rw [div_eq_iff hne]
  rw [← hma.tprod_mul hm1]
  congr 1
  ext n
  ring

private lemma tprod_filter_not_dvd13 {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) / (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hma := multipliable_one_add_pow hq
  have hma13 := multipliable_one_add_pow hq13
  have hne13 : (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => (q ^ 13) ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : (q ^ 13) ^ (n + 1) = -1 := by linear_combination h
      have h2 : ‖(q ^ 13) ^ (n + 1)‖ = 1 := by rw [h1, norm_neg, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q ^ 13‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq13 (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq13)
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hmg : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) =
        fun n => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hsplit : (∏' n : ℕ, (1 + q ^ (n + 1))) =
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) *
      (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) := by
    rw [← hmf.tprod_mul hmg]
    congr 1; ext n; split_ifs <;> ring
  have h13eq : (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) =
      ∏' m : ℕ, (1 + (q ^ 13) ^ (m + 1)) := by
    let e : ℕ → ℕ := fun m => 13 * (m + 1) - 1
    have hinj : Function.Injective e := by
      intro a b hab
      dsimp [e] at hab
      omega
    have hsupp : Function.mulSupport (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) ⊆
        Set.range e := by
      intro n hn
      rw [Function.mem_mulSupport] at hn
      have hdvd : 13 ∣ n + 1 := by
        by_contra h
        simp [h] at hn
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by omega
      refine ⟨k - 1, ?_⟩
      dsimp [e]
      omega
    rw [← hinj.tprod_eq hsupp]
    congr 1; ext m
    have h1 : e m + 1 = 13 * (m + 1) := by dsimp [e]; omega
    rw [h1]
    simp [pow_mul]
  rw [div_eq_iff hne13, hsplit, h13eq]

private lemma Afun_eq_q_prod (z : ℍ) :
    let q := cexp (2 * π * I * (z : ℂ))
    Afun z = q⁻¹ * ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hq_eq : Periodic.qParam 1 (z : ℂ) = q := by
    simp [q, Periodic.qParam]
  have hq_k (k : ℕ) (hk : 0 < k) :
      Periodic.qParam 1 ((scaleH k hk z : ℍ) : ℂ) = q ^ k := by
    simp [q, Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; ring
  have hpre :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
      (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2) = q⁻¹ := by
    simp only [Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_neg, q]
    congr 1
    push_cast
    ring
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hpow2 : (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) ^ 2 =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
    rw [← hmf.tprod_pow 2]
    congr 1; ext n; split_ifs <;> ring
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hdiv1 := tprod_one_sub_sq_div hq
  have hdiv13 := tprod_one_sub_sq_div hq13
  have hdivf := tprod_filter_not_dvd13 hq
  have h13_26 : (q ^ 13) ^ 2 = q ^ 26 := by ring
  rw [h13_26] at hdiv13
  unfold Afun eta2 ModularForm.eta
  simp only [ModularForm.eta_q, hq_eq, hq_k]
  have h_rearrange :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 2) ^ (n + 1))) ^ 2 *
      (Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 13) ^ (n + 1))) ^ 2 /
      ((Periodic.qParam 24 (z : ℂ) * ∏' n, (1 - q ^ (n + 1))) ^ 2 *
        (Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) *
          ∏' n, (1 - (q ^ 26) ^ (n + 1))) ^ 2) =
      ((Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
       (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2)) *
      (((∏' n, (1 - (q ^ 2) ^ (n + 1))) / (∏' n, (1 - q ^ (n + 1)))) /
       ((∏' n, (1 - (q ^ 26) ^ (n + 1))) / (∏' n, (1 - (q ^ 13) ^ (n + 1))))) ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_rearrange, hpre, hdiv1, hdiv13, hdivf, hpow2]

private def realJ (y : ℝ) : ℝ :=
  let q := Real.exp (-2 * Real.pi * y)
  let A := Real.exp (2 * Real.pi * y) *
    ∏' n : ℕ, (if 13 ∣ n + 1 then 1 else (1 + q ^ (n + 1)) ^ 2)
  A - 2 + 1 / A

private lemma Jfun_I_mul_real {y : ℝ} (hy : 0 < y) :
    Jfun ⟨I * (y : ℂ), by simpa using hy⟩ = (realJ y : ℂ) := by
  let z : ℍ := ⟨I * (y : ℂ), by simpa using hy⟩
  have hA := Afun_eq_q_prod z
  have hq : cexp (2 * π * I * (z : ℂ)) = ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp only [z, ofReal_mul, ofReal_neg, ofReal_ofNat]
    have hI : I * I = -1 := I_mul_I
    linear_combination (2 * (π : ℂ) * (y : ℂ)) * hI
  have hqinv : (cexp (2 * π * I * (z : ℂ)))⁻¹ = ((Real.exp (2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [hq, ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 2; ring
  have hprod :
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + cexp (2 * π * I * (z : ℂ)) ^ (n + 1)) ^ 2)) =
      ((∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hq]
    have hcast : (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else
        (1 + ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n + 1)) ^ 2) =
        fun n : ℕ => Complex.ofRealHom (if 13 ∣ n + 1 then (1 : ℝ) else
          (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      ext n; split_ifs <;> simp
    rw [hcast]
    have hreal_m : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
        (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      have hqr1 : ‖Real.exp (-2 * Real.pi * y)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have hfn : (fun n : ℕ => (1 : ℝ) + if 13 ∣ n + 1 then (0 : ℝ) else
          Real.exp (-2 * Real.pi * y) ^ (n + 1)) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else 1 + Real.exp (-2 * Real.pi * y) ^ (n + 1) := by
        ext n; split_ifs <;> simp
      have h1 : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) := by
        rw [← hfn]
        refine multipliable_one_add_of_summable
          (f := fun n => if 13 ∣ n + 1 then (0 : ℝ) else Real.exp (-2 * Real.pi * y) ^ (n + 1)) ?_
        have hsum : Summable (fun n : ℕ => ‖Real.exp (-2 * Real.pi * y) ^ (n + 1)‖) := by
          simpa using (summable_nat_add_iff 1).mpr
            (summable_geometric_of_lt_one (norm_nonneg _) hqr1)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
        split_ifs
        · simp; positivity
        · exact le_rfl
      have h2 : (fun n : ℕ => (if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else
            (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2 := by
        ext n; split_ifs <;> simp
      rw [← h2]
      exact h1.pow 2
    exact (hreal_m.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm
  have hA_eq : Afun z =
      ((Real.exp (2 * Real.pi * y) *
        ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hA, hqinv, hprod, Complex.ofReal_mul]
  change Afun z - 2 + (Afun z)⁻¹ = (realJ y : ℂ)
  rw [hA_eq]
  unfold realJ
  push_cast
  simp [one_div]

/-! ### Section 2: Exact weight-1 transformation law for `eta2` on `SL(2, ℤ)` -/

private lemma coe_sl_num (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.num γ z = (γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ) := by
  simp [UpperHalfPlane.num]

private lemma coe_sl_denom (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma coe_sl_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  change (((mapGL ℝ γ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  exact congrArg₂ (· / ·) (coe_sl_num γ z) (coe_sl_denom γ z)

private def zeta12 : ℂ := cexp (π * I / 6)

private lemma zeta12_pow_12 : zeta12 ^ 12 = 1 := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have : ((12 : ℕ) : ℂ) * (↑π * I / 6) = 2 * ↑π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma zeta12_pow_9 : zeta12 ^ 9 = -I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((9 : ℕ) : ℂ) * (↑π * I / 6) = ↑π * I + ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private lemma zeta12_pow_3 : zeta12 ^ 3 = I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((3 : ℕ) : ℂ) * (↑π * I / 6) = ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_pi_div_two_mul_I]

private lemma zeta12_pow_zmod (a b : ZMod 12) :
    zeta12 ^ (a + b).val = zeta12 ^ a.val * zeta12 ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val = (a.val + b.val) % 12 := ZMod.val_add a b
  rw [hmod]
  have hdiv := Nat.div_add_mod (a.val + b.val) 12
  calc zeta12 ^ ((a.val + b.val) % 12)
      = (zeta12 ^ 12) ^ ((a.val + b.val) / 12) * zeta12 ^ ((a.val + b.val) % 12) := by
          rw [zeta12_pow_12, one_pow, one_mul]
    _ = zeta12 ^ (12 * ((a.val + b.val) / 12) + (a.val + b.val) % 12) := by
          rw [← pow_mul, ← pow_add]
    _ = zeta12 ^ (a.val + b.val) := by rw [hdiv]

private lemma zeta12_zpow_eq_zmod (n : ℤ) :
    zeta12 ^ n = zeta12 ^ ((n : ZMod 12).val) := by
  have hne : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have h12 : (zeta12 : ℂ) ^ (12 : ℤ) = 1 := by exact_mod_cast zeta12_pow_12
  have hrem : n = 12 * (n / 12) + (n % 12) := by omega
  have hnn : 0 ≤ n % 12 := Int.emod_nonneg n (by decide)
  have hval : ((n : ZMod 12).val : ℤ) = n % 12 := by
    have hlt : (n % 12).toNat < 12 := by omega
    have hcast : (n : ZMod 12) = (((n % 12).toNat : ℕ) : ZMod 12) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      exact (ZMod.intCast_mod n 12).symm
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  conv_lhs => rw [hrem]
  rw [zpow_add₀ hne, zpow_mul, h12, one_zpow, one_mul, ← hval, zpow_natCast]

private lemma eta2_slash_T : eta2 ∣[(1 : ℤ)] ModularGroup.T = zeta12 • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.T z = 1 := by
    rw [coe_sl_denom]; simp [ModularGroup.T]
  rw [hden, one_zpow, mul_one]
  unfold eta2 ModularForm.eta zeta12
  have hq1 : Periodic.qParam 1 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = Periodic.qParam 1 (z : ℂ) := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one, div_one]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hq24 : Periodic.qParam 24 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 =
      cexp (↑π * I / 6) * Periodic.qParam 24 (z : ℂ) ^ 2 := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod : (∏' n, (1 - ModularForm.eta_q n (((1 : ℝ) +ᵥ z : ℍ) : ℂ))) =
      ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) := by
    congr 1; ext n; rw [ModularForm.eta_q, ModularForm.eta_q, hq1]
  rw [mul_pow, mul_pow, hq24, hprod]
  ring

private lemma eta2_slash_S : eta2 ∣[(1 : ℤ)] ModularGroup.S = (-I) • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
    rw [coe_sl_denom]; simp [ModularGroup.S]
  rw [hden, zpow_neg_one]
  have he : ModularForm.eta (-(z : ℂ)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta z) := by
    simpa [neg_div, one_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  have hsq (w : ℂ) (hw : w ≠ 0) : Complex.sqrt w ^ 2 = w := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.log w * (2 : ℂ)⁻¹) = Complex.log w := by push_cast; ring
    rw [this, Complex.exp_log hw]
  have hsqI : Complex.sqrt I ^ 2 = I := hsq I I_ne_zero
  have hsqz : Complex.sqrt (z : ℂ) ^ 2 = (z : ℂ) := hsq (z : ℂ) z.ne_zero
  have hinvI : (I : ℂ)⁻¹ = -I := inv_I
  simp only [eta2, inv_neg]
  rw [he, mul_pow, mul_pow, inv_pow, hsqI, hsqz, hinvI]
  field_simp [z.ne_zero]

private lemma exists_eta2_multiplier (γ : SL(2, ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] γ = c • eta2 := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  refine Subgroup.closure_induction (p := fun g _ => ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] g = c • eta2)
    ?_ ?_ ?_ ?_ hmem
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨-I, neg_ne_zero.mpr I_ne_zero, eta2_slash_S⟩
    · exact ⟨zeta12, Complex.exp_ne_zero _, eta2_slash_T⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · rintro g h _ _ ⟨c₁, hc₁, hg⟩ ⟨c₂, hc₂, hh⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [SlashAction.slash_mul, hg, SL_smul_slash, hh, smul_smul]
  · rintro g _ ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 : eta2 = (eta2 ∣[(1 : ℤ)] g) ∣[(1 : ℤ)] g⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hg, SL_smul_slash] at h1
    have h2 := congr_arg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hc] using h2.symm

private def epsFun (γ : SL(2, ℤ)) : ℂ := (eta2 ∣[(1 : ℤ)] γ) UpperHalfPlane.I / eta2 UpperHalfPlane.I

private lemma eta2_slash_eq_eps (γ : SL(2, ℤ)) :
    eta2 ∣[(1 : ℤ)] γ = epsFun γ • eta2 := by
  obtain ⟨c, _, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI, hc]

private lemma eps_ne_zero (γ : SL(2, ℤ)) : epsFun γ ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI]; exact hc0

private lemma eta2_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    eta2 (γ • z) = epsFun γ * UpperHalfPlane.denom γ z * eta2 z := by
  have h := congr_fun (eta2_slash_eq_eps γ) z
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, zpow_neg_one] at h
  have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have h' := congr_arg (· * UpperHalfPlane.denom γ z) h
  field_simp [hden] at h' ⊢
  linear_combination h'

private def epsHom : SL(2, ℤ) →* ℂ where
  toFun := epsFun
  map_one' := by
    unfold epsFun
    rw [SlashAction.slash_one, div_self (eta2_ne_zero _)]
  map_mul' g h := by
    have h1 : eta2 ∣[(1 : ℤ)] (g * h) = (epsFun g * epsFun h) • eta2 := by
      rw [SlashAction.slash_mul, eta2_slash_eq_eps g, SL_smul_slash, eta2_slash_eq_eps h, smul_smul]
    have h2 := eta2_slash_eq_eps (g * h)
    have hI := congr_fun (h2.symm.trans h1) UpperHalfPlane.I
    simp only [Pi.smul_apply, smul_eq_mul] at hI
    exact mul_right_cancel₀ (eta2_ne_zero _) hI

private lemma eps_T : epsHom ModularGroup.T = zeta12 := by
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.T).symm.trans eta2_slash_T) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_S : epsHom ModularGroup.S = zeta12 ^ 9 := by
  rw [zeta12_pow_9]
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.S).symm.trans eta2_slash_S) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_inv (γ : SL(2, ℤ)) : epsHom γ⁻¹ = (epsHom γ)⁻¹ := by
  have h1 : epsHom γ * epsHom γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact eq_inv_of_mul_eq_one_right h1

private lemma eps_S_inv : epsHom (ModularGroup.S⁻¹) = zeta12 ^ 3 := by
  rw [eps_inv, eps_S, zeta12_pow_9, zeta12_pow_3]
  have : (-I) * I = 1 := by simp
  exact (eq_inv_of_mul_eq_one_right this).symm

private lemma eps_T_zpow (n : ℤ) : epsHom (ModularGroup.T ^ n) = zeta12 ^ ((n : ZMod 12).val) := by
  have h : epsHom (ModularGroup.T ^ n) = zeta12 ^ n := by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow, eps_T, zpow_natCast]
    | negSucc k =>
      rw [zpow_negSucc, eps_inv, map_pow, eps_T, zpow_negSucc]
  rw [h, zeta12_zpow_eq_zmod]

/-! Computable word evaluator for `SL(2, ℤ)` -/

private inductive Step
  | S
  | Si
  | T (n : ℤ)
  deriving DecidableEq

private abbrev Mat2Z := ℤ × ℤ × ℤ × ℤ

private def matMul (A B : Mat2Z) : Mat2Z :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def matInv (A : Mat2Z) : Mat2Z := (A.2.2.2, -A.2.1, -A.2.2.1, A.1)

private def matNeg (A : Mat2Z) : Mat2Z := (-A.1, -A.2.1, -A.2.2.1, -A.2.2.2)

private def matDet (A : Mat2Z) : ℤ := A.1 * A.2.2.2 - A.2.1 * A.2.2.1

private def stepMat : Step → Mat2Z
  | .S => (0, -1, 1, 0)
  | .Si => (0, 1, -1, 0)
  | .T n => (1, n, 0, 1)

private def wordMat : List Step → Mat2Z
  | [] => (1, 0, 0, 1)
  | s :: ws => matMul (stepMat s) (wordMat ws)

private def stepExp : Step → ZMod 12
  | .S => 9
  | .Si => 3
  | .T n => (n : ZMod 12)

private def wordExp : List Step → ZMod 12
  | [] => 0
  | s :: ws => stepExp s + wordExp ws

private def stepSL : Step → SL(2, ℤ)
  | .S => ModularGroup.S
  | .Si => ModularGroup.S⁻¹
  | .T n => ModularGroup.T ^ n

private def wordSL : List Step → SL(2, ℤ)
  | [] => 1
  | s :: ws => stepSL s * wordSL ws

private def slToMat2Z (g : SL(2, ℤ)) : Mat2Z := (g 0 0, g 0 1, g 1 0, g 1 1)

private lemma slToMat2Z_one : slToMat2Z 1 = (1, 0, 0, 1) := by
  simp [slToMat2Z]

private lemma slToMat2Z_mul (g h : SL(2, ℤ)) :
    slToMat2Z (g * h) = matMul (slToMat2Z g) (slToMat2Z h) := by
  simp [slToMat2Z, matMul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slToMat2Z_inv (g : SL(2, ℤ)) :
    slToMat2Z g⁻¹ = matInv (slToMat2Z g) := by
  have h1 : (g⁻¹ : SL(2, ℤ)).1 = Matrix.adjugate g.1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
  simp [slToMat2Z, matInv, h1, Matrix.adjugate_fin_two]

private lemma slToMat2Z_neg (g : SL(2, ℤ)) :
    slToMat2Z (-g) = matNeg (slToMat2Z g) := by
  simp [slToMat2Z, matNeg]

private lemma slToMat2Z_inj : Function.Injective slToMat2Z := by
  intro g h hEq
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [slToMat2Z]

private lemma slToMat2Z_stepSL (s : Step) : slToMat2Z (stepSL s) = stepMat s := by
  cases s with
  | S => simp [stepSL, stepMat, slToMat2Z, ModularGroup.S]
  | Si =>
    rw [stepSL, slToMat2Z_inv]
    simp [stepMat, slToMat2Z, matInv, ModularGroup.S]
  | T n =>
    simp [stepSL, stepMat, slToMat2Z, ModularGroup.coe_T_zpow]

private lemma slToMat2Z_wordSL (w : List Step) : slToMat2Z (wordSL w) = wordMat w := by
  induction w with
  | nil => exact slToMat2Z_one
  | cons s ws ih =>
    rw [wordSL, wordMat, slToMat2Z_mul, slToMat2Z_stepSL, ih]

private lemma eps_wordSL (w : List Step) : epsHom (wordSL w) = zeta12 ^ (wordExp w).val := by
  induction w with
  | nil => simp [wordSL, wordExp]
  | cons s ws ih =>
    rw [wordSL, wordExp, map_mul, ih, zeta12_pow_zmod]
    congr 1
    cases s with
    | S => rw [stepSL, stepExp, eps_S]; rfl
    | Si => rw [stepSL, stepExp, eps_S_inv]; rfl
    | T n => rw [stepSL, stepExp, eps_T_zpow]

/-! ### Section 3: `Gamma0 26`-invariance of `Afun` via 42-coset Schreier lemma -/

private lemma conj_Gamma0_26_sl (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26) (k : ℕ) (hk : k ∣ 26) :
    ∃ γk : SL(2, ℤ),
      slToMat2Z γk = (γ 0 0, (k : ℤ) * γ 0 1, γ 1 0 / (k : ℤ), γ 1 1) := by
  have hdvd26 : (26 : ℤ) ∣ γ 1 0 := by
    have h0 : (γ 1 0 : ZMod 26) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hkdvd : (k : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hk) hdvd26
  have hdet : γ 0 0 * γ 1 1 - ((k : ℤ) * γ 0 1) * (γ 1 0 / (k : ℤ)) = 1 := by
    have hmul : (k : ℤ) * (γ 1 0 / (k : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hkdvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  refine ⟨⟨!![γ 0 0, (k : ℤ) * γ 0 1; γ 1 0 / (k : ℤ), γ 1 1], ?_⟩, ?_⟩
  · simpa [Matrix.det_fin_two] using hdet
  · simp [slToMat2Z]

private lemma scaleH_smul_eq (γ γk : SL(2, ℤ)) (k : ℕ) (hk : 0 < k)
    (h00 : γk 0 0 = γ 0 0) (h01 : γk 0 1 = (k : ℤ) * γ 0 1)
    (h10 : (k : ℤ) * γk 1 0 = γ 1 0) (h11 : γk 1 1 = γ 1 1) (z : ℍ) :
    scaleH k hk (γ • z) = γk • scaleH k hk z ∧
      UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
  have h10c : (k : ℂ) * (γk 1 0 : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast h10
  have hden : UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
    rw [coe_sl_denom, coe_sl_denom, coe_scaleH, h11]
    linear_combination (z : ℂ) * h10c
  refine ⟨?_, hden⟩
  ext
  rw [coe_scaleH, coe_sl_smul, coe_sl_smul, coe_scaleH]
  have hden_eq : (γk 1 0 : ℂ) * ((k : ℂ) * (z : ℂ)) + (γk 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
    rw [h11]; linear_combination (z : ℂ) * h10c
  rw [hden_eq, ← mul_div_assoc, h00, h01]
  push_cast
  ring

private def conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) : SL(2, ℤ) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose

private lemma slToMat2Z_conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) :
    slToMat2Z (conjK k hk γ) = (γ.1 0 0, (k : ℤ) * γ.1 0 1, γ.1 1 0 / (k : ℤ), γ.1 1 1) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose_spec

private lemma conjK_one (k : ℕ) (hk : k ∣ 26) : conjK k hk 1 = 1 := by
  apply slToMat2Z_inj
  rw [slToMat2Z_conjK, slToMat2Z_one]
  simp

private lemma conjK_mul (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) (g h : Gamma0 26) :
    conjK k hk (g * h) = conjK k hk g * conjK k hk h := by
  apply slToMat2Z_inj
  rw [slToMat2Z_mul, slToMat2Z_conjK, slToMat2Z_conjK, slToMat2Z_conjK]
  have hg : (k : ℤ) ∣ g.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.2))
  have hh : (k : ℤ) ∣ h.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h.2))
  rcases hg with ⟨gc, hgc⟩
  rcases hh with ⟨hc, hhc⟩
  have hkZ : (k : ℤ) ≠ 0 := by omega
  have hm00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matMul, Prod.mk.injEq, hm00, hm01, hm10, hm11, hgc, hhc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring
  · ring
  · rw [Int.mul_ediv_cancel_left _ hkZ, Int.mul_ediv_cancel_left _ hkZ]
    have : (k : ℤ) * gc * h.1 0 0 + g.1 1 1 * ((k : ℤ) * hc) =
        (k : ℤ) * (gc * h.1 0 0 + g.1 1 1 * hc) := by ring
    rw [this, Int.mul_ediv_cancel_left _ hkZ]
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring

private def conjKHom (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : Gamma0 26 →* SL(2, ℤ) where
  toFun := conjK k hk
  map_one' := conjK_one k hk
  map_mul' := conjK_mul k hk hk0

private def chi26 : Gamma0 26 →* ℂ where
  toFun γ :=
    epsHom (conjKHom 2 (by decide) (by decide) γ) *
    epsHom (conjKHom 13 (by decide) (by decide) γ) *
    (epsHom (conjKHom 1 (by decide) (by decide) γ))⁻¹ *
    (epsHom (conjKHom 26 (by decide) (by decide) γ))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv]
    ring

private lemma Afun_smul_Gamma0_26 (γ : Gamma0 26) (z : ℍ) :
    Afun (γ.1 • z) = chi26 γ * Afun z := by
  have hstep (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) :
      eta2 (scaleH k hk0 (γ.1 • z)) =
        epsHom (conjKHom k hk hk0 γ) * UpperHalfPlane.denom γ.1 z * eta2 (scaleH k hk0 z) := by
    have hs := slToMat2Z_conjK k hk γ
    have hkdvd : (k : ℤ) ∣ γ.1 1 0 :=
      dvd_trans (Int.ofNat_dvd.mpr hk)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp γ.2))
    have h00 : (conjKHom k hk hk0 γ) 0 0 = γ.1 0 0 := by
      have := congr_arg Prod.fst hs; exact this
    have h01 : (conjKHom k hk hk0 γ) 0 1 = (k : ℤ) * γ.1 0 1 := by
      have := congr_arg (fun p => p.2.1) hs; exact this
    have h10 : (k : ℤ) * (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 := by
      have h10' : (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 / (k : ℤ) :=
        congr_arg (fun p => p.2.2.1) hs
      rw [h10', Int.mul_ediv_cancel' hkdvd]
    have h11 : (conjKHom k hk hk0 γ) 1 1 = γ.1 1 1 := by
      have := congr_arg (fun p => p.2.2.2) hs; exact this
    obtain ⟨hsmul, hden⟩ := scaleH_smul_eq γ.1 (conjKHom k hk hk0 γ) k hk0 h00 h01 h10 h11 z
    rw [hsmul, eta2_smul_eq, hden]
    rfl
  have h1 : eta2 (γ.1 • z) = epsHom (conjKHom 1 (by decide) (by decide) γ) *
      UpperHalfPlane.denom γ.1 z * eta2 z := by
    have h1' := hstep 1 (by decide) (by decide)
    have hs1 : scaleH 1 (by decide) (γ.1 • z) = γ.1 • z := by ext; simp [coe_scaleH]
    have hs1' : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
    rwa [hs1, hs1'] at h1'
  have h2 := hstep 2 (by decide) (by decide)
  have h13 := hstep 13 (by decide) (by decide)
  have h26 := hstep 26 (by decide) (by decide)
  have hden : UpperHalfPlane.denom γ.1 z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have he1 : epsHom (conjKHom 1 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  have he26 : epsHom (conjKHom 26 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  unfold Afun chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h2, h13, h1, h26]
  field_simp [hden, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]

private def kerChi26 : Subgroup SL(2, ℤ) :=
  (chi26.ker).map (Gamma0 26).subtype

private lemma mem_kerChi26_iff {γ : SL(2, ℤ)} :
    γ ∈ kerChi26 ↔ ∃ h : γ ∈ Gamma0 26, chi26 ⟨γ, h⟩ = 1 := by
  simp [kerChi26, MonoidHom.mem_ker]

private lemma neg_one_mem_kerChi26 : (-1 : SL(2, ℤ)) ∈ kerChi26 := by
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 26 := by
    rw [Gamma0_mem]; simp
  refine mem_kerChi26_iff.mpr ⟨hmem, ?_⟩
  have hck (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : conjKHom k hk hk0 ⟨-1, hmem⟩ = -1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_neg, slToMat2Z_one]
    simp [matNeg]
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hck]
  have hne : epsHom (-1 : SL(2, ℤ)) ≠ 0 := eps_ne_zero _
  field_simp [hne]

private lemma mem_kerChi26_of_words (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26)
    (w1 w2 w13 w26 : List Step)
    (h1 : wordMat w1 = (γ 0 0, γ 0 1, γ 1 0, γ 1 1))
    (h2 : wordMat w2 = (γ 0 0, 2 * γ 0 1, γ 1 0 / 2, γ 1 1))
    (h13 : wordMat w13 = (γ 0 0, 13 * γ 0 1, γ 1 0 / 13, γ 1 1))
    (h26 : wordMat w26 = (γ 0 0, 26 * γ 0 1, γ 1 0 / 26, γ 1 1))
    (hexp : wordExp w2 + wordExp w13 = wordExp w1 + wordExp w26) :
    γ ∈ kerChi26 := by
  refine mem_kerChi26_iff.mpr ⟨hγ, ?_⟩
  have hc1 : conjKHom 1 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h1]
    simp
  have hc2 : conjKHom 2 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w2 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h2]
    rfl
  have hc13 : conjKHom 13 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w13 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h13]
    rfl
  have hc26 : conjKHom 26 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w26 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h26]
    rfl
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hc1, hc2, hc13, hc26, eps_wordSL]
  have hne1 : zeta12 ^ (wordExp w1).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hne26 : zeta12 ^ (wordExp w26).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have heq : zeta12 ^ (wordExp w2).val * zeta12 ^ (wordExp w13).val =
      zeta12 ^ (wordExp w1).val * zeta12 ^ (wordExp w26).val := by
    rw [← zeta12_pow_zmod, ← zeta12_pow_zmod, hexp]
  field_simp [hne1, hne26]
  exact heq

/-! 42-coset Schreier table and 13 generators for `Gamma0 26` -/

private inductive EdgeKind
  | one
  | negOne
  | gen (k : Fin 13)
  | negGen (k : Fin 13)
  | invGen (k : Fin 13)
  | negInvGen (k : Fin 13)
  deriving DecidableEq

private def repMatData : Array Mat2Z := #[
  (1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, -1),
  (0, -1, 1, 2), (0, -1, 1, -2), (0, -1, 1, 3), (-1, 0, 2, -1),
  (0, -1, 1, -3), (-1, 0, -2, -1), (0, -1, 1, 4), (-1, 0, 3, -1),
  (-1, 1, 2, -3), (0, -1, 1, -4), (-1, 0, -3, -1), (-1, -1, -2, -3),
  (0, -1, 1, 5), (-1, 0, 4, -1), (-1, -1, 3, 2), (-1, 1, 3, -4),
  (-1, 2, 2, -5), (0, -1, 1, -5), (-1, 0, -4, -1), (-1, -1, -3, -4),
  (-1, 1, -3, 2), (-1, -2, -2, -5), (0, -1, 1, 6), (-1, 1, 4, -5),
  (-1, -2, 3, 5), (-1, 2, 3, -7), (0, -1, 1, -6), (-1, -1, -4, -5),
  (-1, -2, -3, -7), (-1, 2, -3, 5), (-1, 2, 4, -9), (-1, 3, 3, -10),
  (-1, -2, -4, -9), (-1, -3, -3, -10), (-1, 3, 4, -13), (-1, 4, 3, -13),
  (3, 1, -13, -4), (4, 1, -13, -3)
]

private def genMatData : Array Mat2Z := #[
  (-55, -13, 182, 43),
  (-49, -11, 156, 35),
  (-25, -8, -78, -25),
  (-25, -6, -104, -25),
  (-23, -5, -78, -17),
  (-23, 5, 78, -17),
  (-11, -3, 26, 7),
  (-11, 3, -26, 7),
  (-9, -1, -26, -3),
  (-9, 1, 26, -3),
  (-5, -1, 26, 5),
  (-5, 1, -26, 5),
  (-1, -1, 0, -1)
]

private def genWordsData : Array (List Step × List Step × List Step × List Step) := #[
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (4), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (10), .Si, .T (2), .S, .T (1)], [.T (-4), .Si, .T (-14), .S, .T (3)], [.T (-8), .Si, .T (-7), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-5), .Si, .T (2), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (2), .Si, .T (-2), .Si, .T (4), .Si, .T (-2), .Si], [.T (-4), .Si, .T (12), .Si, .T (3)], [.T (-8), .Si, .T (6), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (8), .Si, .T (-3), .S], [.Si, .T (-2), .Si, .T (-2), .Si, .T (4), .Si, .T (3), .Si, .T (1)], [.T (4), .Si, .T (-6), .Si, .T (4)], [.T (8), .Si, .T (-3), .Si, .T (8)]),
  ([.Si, .T (-4), .Si, .T (6), .Si, .T (-4), .S], [.Si, .T (-2), .Si, .T (12), .Si, .T (-2), .S], [.T (3), .Si, .T (-8), .Si, .T (3)], [.T (6), .Si, .T (-4), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (3), .Si, .T (2), .Si, .T (-4), .Si], [.Si, .T (-2), .Si, .T (-3), .Si, .T (4), .Si, .T (2), .Si, .T (1)], [.T (4), .Si, .T (6), .S, .T (3)], [.T (8), .Si, .T (3), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (-2), .Si, .T (4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (-4), .Si, .T (-2), .S, .T (-1)], [.T (-4), .Si, .T (-6), .S, .T (-3)], [.T (-8), .Si, .T (-3), .S, .T (-6)]),
  ([.Si, .T (2), .Si, .T (-3), .Si, .T (-4), .Si], [.Si, .T (1), .Si, .T (-6), .Si, .T (-2), .Si], [.T (-6), .Si, .T (-2), .S, .T (3)], [.T (-11), .S, .T (7)]),
  ([.Si, .T (-2), .Si, .T (3), .Si, .T (4), .Si], [.Si, .T (-1), .Si, .T (6), .Si, .T (2), .Si], [.T (6), .Si, .T (2), .S, .T (-3)], [.T (11), .Si, .T (-7)]),
  ([.Si, .T (-3), .Si, .T (-9), .Si], [.Si, .T (-1), .Si, .T (2), .Si, .T (-4), .S], [.T (4), .Si, .T (-2), .Si, .T (1)], [.T (9), .Si, .T (3)]),
  ([.Si, .T (3), .Si, .T (9), .S], [.Si, .T (1), .Si, .T (-2), .Si, .T (4), .S], [.T (-4), .Si, .T (2), .Si, .T (-1)], [.T (-9), .S, .T (-3)]),
  ([.Si, .T (5), .Si, .T (-5), .Si], [.Si, .T (3), .Si, .T (2), .Si, .T (-2), .S], [.T (-2), .Si, .T (2), .Si, .T (3)], [.T (-5), .S, .T (5)]),
  ([.Si, .T (-5), .Si, .T (5), .S], [.Si, .T (-3), .Si, .T (-2), .Si, .T (2), .S], [.T (2), .Si, .T (-2), .Si, .T (-3)], [.T (5), .Si, .T (-5)]),
  ([.S, .S, .T (1)], [.S, .S, .T (2)], [.S, .S, .T (13)], [.S, .S, .T (26)])
]

private def edgeSData : Array (Fin 42 × EdgeKind) := #[
  (1, .one), (0, .negOne), (3, .negInvGen 12), (2, .gen 12),
  (7, .one), (9, .one), (11, .one), (4, .negOne),
  (14, .one), (5, .negOne), (17, .one), (6, .negOne),
  (18, .negOne), (22, .one), (8, .negOne), (24, .one),
  (16, .gen 10), (10, .negOne), (12, .one), (20, .negInvGen 6),
  (19, .gen 6), (21, .negGen 11), (13, .negOne), (25, .invGen 7),
  (15, .negOne), (23, .negGen 7), (27, .negGen 10), (26, .negGen 10),
  (29, .negGen 6), (28, .invGen 6), (31, .negGen 11), (30, .negGen 11),
  (33, .negInvGen 7), (32, .gen 7), (37, .invGen 4), (36, .gen 5),
  (35, .negInvGen 5), (34, .negGen 4), (40, .one), (41, .one),
  (38, .negOne), (39, .negOne)
]

private def edgeTData : Array (Fin 42 × EdgeKind) := #[
  (0, .negGen 12), (2, .one), (4, .one), (1, .one),
  (6, .one), (3, .one), (10, .one), (9, .invGen 12),
  (5, .one), (15, .one), (16, .one), (18, .one),
  (7, .one), (8, .one), (23, .one), (25, .one),
  (26, .one), (20, .invGen 6), (28, .one), (11, .one),
  (12, .one), (13, .one), (31, .one), (32, .one),
  (14, .one), (22, .gen 7), (33, .invGen 8), (17, .one),
  (30, .negGen 9), (19, .one), (21, .one), (36, .one),
  (37, .one), (24, .one), (27, .one), (29, .one),
  (38, .negGen 3), (39, .negGen 2), (34, .one), (35, .one),
  (41, .invGen 0), (40, .negGen 1)
]

private def repMat (i : Fin 42) : Mat2Z := repMatData[i.val]'(by simpa [repMatData] using i.2)

private def genMat (k : Fin 13) : Mat2Z := genMatData[k.val]'(by simpa [genMatData] using k.2)

private def genWords (k : Fin 13) : List Step × List Step × List Step × List Step :=
  genWordsData[k.val]'(by simpa [genWordsData] using k.2)

private def edgeS (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeSData[i.val]'(by simpa [edgeSData] using i.2)

private def edgeT (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeTData[i.val]'(by simpa [edgeTData] using i.2)

private lemma repMat_det : ∀ i : Fin 42, matDet (repMat i) = 1 := by decide

private lemma genMat_det : ∀ k : Fin 13, matDet (genMat k) = 1 := by decide

private lemma genMat_c_mod : ∀ k : Fin 13, (genMat k).2.2.1 % 26 = 0 := by decide

private lemma repMat_distinct :
    ∀ i j : Fin 42, (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 → i = j := by decide

private lemma genWords_check :
    ∀ k : Fin 13,
      let g := genMat k
      let ws := genWords k
      wordMat ws.1 = g ∧
      wordMat ws.2.1 = (g.1, 2 * g.2.1, g.2.2.1 / 2, g.2.2.2) ∧
      wordMat ws.2.2.1 = (g.1, 13 * g.2.1, g.2.2.1 / 13, g.2.2.2) ∧
      wordMat ws.2.2.2 = (g.1, 26 * g.2.1, g.2.2.1 / 26, g.2.2.2) ∧
      wordExp ws.2.1 + wordExp ws.2.2.1 = wordExp ws.1 + wordExp ws.2.2.2 := by decide

private def edgeKindMat : EdgeKind → Mat2Z
  | .one => (1, 0, 0, 1)
  | .negOne => (-1, 0, 0, -1)
  | .gen k => genMat k
  | .negGen k => matNeg (genMat k)
  | .invGen k => matInv (genMat k)
  | .negInvGen k => matNeg (matInv (genMat k))

private lemma edgeS_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (0, -1, 1, 0)) (matInv (repMat (edgeS i).1)) =
        edgeKindMat (edgeS i).2 := by decide

private lemma edgeT_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (1, 1, 0, 1)) (matInv (repMat (edgeT i).1)) =
        edgeKindMat (edgeT i).2 := by decide

private def mkSL (M : Mat2Z) (hdet : matDet M = 1) : SL(2, ℤ) :=
  ⟨!![M.1, M.2.1; M.2.2.1, M.2.2.2], by simpa [Matrix.det_fin_two, matDet] using hdet⟩

private lemma slToMat2Z_mkSL (M : Mat2Z) (hdet : matDet M = 1) :
    slToMat2Z (mkSL M hdet) = M := by
  simp [slToMat2Z, mkSL]

private lemma mkSL_00 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 0 = M.1 := rfl
private lemma mkSL_01 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 1 = M.2.1 := rfl
private lemma mkSL_10 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 0 = M.2.2.1 := rfl
private lemma mkSL_11 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 1 = M.2.2.2 := rfl

private def repSL (i : Fin 42) : SL(2, ℤ) := mkSL (repMat i) (repMat_det i)

private def genSL (k : Fin 13) : SL(2, ℤ) := mkSL (genMat k) (genMat_det k)

private lemma genSL_mem_kerChi26 (k : Fin 13) : genSL k ∈ kerChi26 := by
  have hc := genWords_check k
  have hmem : genSL k ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (genMat_c_mod k)
  refine mem_kerChi26_of_words (genSL k) hmem
    (genWords k).1 (genWords k).2.1 (genWords k).2.2.1 (genWords k).2.2.2 ?_ ?_ ?_ ?_ hc.2.2.2.2
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1

private lemma edgeKind_mem_kerChi26 (g : SL(2, ℤ)) (ek : EdgeKind)
    (h : slToMat2Z g = edgeKindMat ek) : g ∈ kerChi26 := by
  cases ek with
  | one =>
    have : g = 1 := slToMat2Z_inj (by rw [h, slToMat2Z_one]; rfl)
    rw [this]; exact kerChi26.one_mem
  | negOne =>
    have : g = -1 := slToMat2Z_inj (by rw [h, slToMat2Z_neg, slToMat2Z_one]; rfl)
    rw [this]; exact neg_one_mem_kerChi26
  | gen k =>
    have : g = genSL k := slToMat2Z_inj (by rw [h, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact genSL_mem_kerChi26 k
  | negGen k =>
    have : g = (-1) * genSL k := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (genSL_mem_kerChi26 k)
  | invGen k =>
    have : g = (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.inv_mem (genSL_mem_kerChi26 k)
  | negInvGen k =>
    have : g = (-1) * (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (kerChi26.inv_mem (genSL_mem_kerChi26 k))

private lemma repSL_distinct {i j : Fin 42} (h : repSL i * (repSL j)⁻¹ ∈ Gamma0 26) : i = j := by
  have hdvd : (26 : ℤ) ∣ (repSL i * (repSL j)⁻¹) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h)
  have hmod : (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 := by
    have heq : (matMul (repMat i) (matInv (repMat j))).2.2.1 = (repSL i * (repSL j)⁻¹) 1 0 := by
      have hm : slToMat2Z (repSL i * (repSL j)⁻¹) = matMul (repMat i) (matInv (repMat j)) := by
        rw [slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
      exact (congr_arg (fun p => p.2.2.1) hm).symm
    rw [heq]
    exact Int.emod_eq_zero_of_dvd hdvd
  exact repMat_distinct i j hmod

private lemma Gamma0_26_le_kerChi26 : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 26 → γ ∈ kerChi26 := by
  let P : SL(2, ℤ) → Prop := fun g =>
    ∀ i : Fin 42, ∃ j : Fin 42, repSL i * g * (repSL j)⁻¹ ∈ kerChi26
  have hP : ∀ g : SL(2, ℤ), P g := by
    intro g
    have hmem : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hmem
    · intro x hx
      rcases hx with rfl | rfl
      · intro i
        refine ⟨(edgeS i).1, edgeKind_mem_kerChi26 _ (edgeS i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hS : slToMat2Z ModularGroup.S = (0, -1, 1, 0) := by
          simp [slToMat2Z, ModularGroup.S]
        rw [hS]
        exact edgeS_check i
      · intro i
        refine ⟨(edgeT i).1, edgeKind_mem_kerChi26 _ (edgeT i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hT : slToMat2Z ModularGroup.T = (1, 1, 0, 1) := by
          simp [slToMat2Z, ModularGroup.T]
        rw [hT]
        exact edgeT_check i
    · intro i
      exact ⟨i, by simp [kerChi26.one_mem]⟩
    · intro x y _ _ hx hy i
      obtain ⟨j, hj⟩ := hx i
      obtain ⟨k, hk⟩ := hy j
      refine ⟨k, ?_⟩
      have hmul : (repSL i * x * (repSL j)⁻¹) * (repSL j * y * (repSL k)⁻¹) =
          repSL i * (x * y) * (repSL k)⁻¹ := by group
      rw [← hmul]
      exact kerChi26.mul_mem hj hk
    · intro x _ hx
      let f : Fin 42 → Fin 42 := fun i => (hx i).choose
      have hf : ∀ i, repSL i * x * (repSL (f i))⁻¹ ∈ kerChi26 := fun i => (hx i).choose_spec
      have hinj : Function.Injective f := by
        intro a b hab
        have ha := (mem_kerChi26_iff.mp (hf a)).1
        have hb := (mem_kerChi26_iff.mp (hf b)).1
        have h1 : repSL a * (repSL b)⁻¹ =
            (repSL a * x * (repSL (f a))⁻¹) * (repSL b * x * (repSL (f b))⁻¹)⁻¹ := by
          rw [hab]; group
        exact repSL_distinct (by rw [h1]; exact (Gamma0 26).mul_mem ha ((Gamma0 26).inv_mem hb))
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      intro k
      obtain ⟨i, rfl⟩ := hsurj k
      refine ⟨i, ?_⟩
      have hinv : (repSL i * x * (repSL (f i))⁻¹)⁻¹ = repSL (f i) * x⁻¹ * (repSL i)⁻¹ := by group
      rw [← hinv]
      exact kerChi26.inv_mem (hf i)
  intro γ hγ
  obtain ⟨j, hj⟩ := hP γ 0
  have h0 : repSL 0 = 1 := slToMat2Z_inj (by rw [repSL, slToMat2Z_mkSL, slToMat2Z_one]; rfl)
  rw [h0, one_mul] at hj
  have hjG : γ * (repSL j)⁻¹ ∈ Gamma0 26 := (mem_kerChi26_iff.mp hj).1
  have hrepj : repSL j ∈ Gamma0 26 := by
    have : (repSL j)⁻¹ = γ⁻¹ * (γ * (repSL j)⁻¹) := by group
    have hinv : (repSL j)⁻¹ ∈ Gamma0 26 := by
      rw [this]; exact (Gamma0 26).mul_mem ((Gamma0 26).inv_mem hγ) hjG
    simpa using (Gamma0 26).inv_mem hinv
  have hj0 : j = 0 := by
    apply repSL_distinct
    rw [h0, inv_one, mul_one]
    exact hrepj
  subst hj0
  simpa [h0] using hj

private lemma Afun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Afun (γ • z) = Afun z := by
  have hk := Gamma0_26_le_kerChi26 γ hγ
  obtain ⟨hγ', hchi⟩ := mem_kerChi26_iff.mp hk
  have h := Afun_smul_Gamma0_26 ⟨γ, hγ'⟩ z
  rw [hchi, one_mul] at h
  exact h

private lemma Jfun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Jfun (γ • z) = Jfun z := by
  unfold Jfun
  rw [Afun_Gamma0_26_invariant hγ z]

private lemma Gamma0_130_le_Gamma0_26 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 130) : γ ∈ Gamma0 26 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by decide : (26 : ℤ) ∣ 130) hγ

private lemma Ffun_Gamma0_130_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 130) (z : ℍ) :
    Ffun (γ • z) = Ffun z := by
  have h26 : γ ∈ Gamma0 26 := Gamma0_130_le_Gamma0_26 hγ
  have hJ1 : Jfun (γ • z) = Jfun z := Jfun_Gamma0_26_invariant h26 z
  have h130dvd : (130 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have h5dvd : (5 : ℤ) ∣ γ 1 0 := dvd_trans (by decide : (5 : ℤ) ∣ 130) h130dvd
  have hdet5 : γ 0 0 * γ 1 1 - (5 * γ 0 1) * (γ 1 0 / 5) = 1 := by
    have hmul : (5 : ℤ) * (γ 1 0 / 5) = γ 1 0 := Int.mul_ediv_cancel' h5dvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  let γ5 : SL(2, ℤ) := ⟨!![γ 0 0, 5 * γ 0 1; γ 1 0 / 5, γ 1 1], by
    simpa [Matrix.det_fin_two] using hdet5⟩
  have hγ5_26 : γ5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases h130dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    show γ 1 0 / 5 = 26 * c
    rw [hc]
    have : (130 : ℤ) * c = 5 * (26 * c) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hsmul5 : scaleH 5 (by decide) (γ • z) = γ5 • scaleH 5 (by decide) z := by
    refine (scaleH_smul_eq γ γ5 5 (by decide) rfl rfl ?_ rfl z).1
    exact Int.mul_ediv_cancel' h5dvd
  have hJ5 : Jfun (scaleH 5 (by decide) (γ • z)) = Jfun (scaleH 5 (by decide) z) := by
    rw [hsmul5, Jfun_Gamma0_26_invariant hγ5_26]
  unfold Ffun
  rw [hJ1, hJ5]

/-! ### Section 4: Atkin-Lehner involutions and 8-cusp decomposition on `Gamma0 130` -/

private def mkGLPos (a b c d : ℝ) (hdet : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
    simpa [Matrix.det_fin_two] using hdet.ne')

private lemma mkGLPos_det (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    0 < (mkGLPos a b c d hdet).det.val := by
  simpa [mkGLPos, Matrix.det_fin_two] using hdet

private lemma coe_mkGLPos_smul (a b c d : ℝ) (hdet : 0 < a * d - b * c) (z : ℍ) :
    ((mkGLPos a b c d hdet • z : ℍ) : ℂ) =
      ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (mkGLPos_det a b c d hdet)]
  simp [mkGLPos, UpperHalfPlane.num, UpperHalfPlane.denom]

private def W26 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 26 0 (by norm_num)

private lemma Afun_W26 (z : ℍ) : Afun (W26 • z) = Afun z := by
  have hW : ((W26 • z : ℍ) : ℂ) = -1 / (26 * (z : ℂ)) := by
    rw [W26, coe_mkGLPos_smul]; push_cast; ring
  have hStep (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k * m = 26) :
      scaleH k hk (W26 • z) = ModularGroup.S • scaleH m hm z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    have hkmc : (k : ℂ) * (m : ℂ) = 26 := by exact_mod_cast hkm
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hkc, hmc, z.ne_zero]
    linear_combination -(z : ℂ) * hkmc
  have h1 : W26 • z = ModularGroup.S • scaleH 26 (by decide) z := by
    have := hStep 1 26 (by decide) (by decide) rfl
    have hs : scaleH 1 (by decide) (W26 • z) = W26 • z := by ext; simp [coe_scaleH]
    rwa [hs] at this
  have h2 := hStep 2 13 (by decide) (by decide) rfl
  have h13 := hStep 13 2 (by decide) (by decide) rfl
  have h26 := hStep 26 1 (by decide) (by decide) rfl
  have hs1 : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
  rw [hs1] at h26
  have hS (w : ℍ) : eta2 (ModularGroup.S • w) = (-I) * (w : ℂ) * eta2 w := by
    rw [eta2_smul_eq, show epsFun ModularGroup.S = epsHom ModularGroup.S from rfl,
      eps_S, zeta12_pow_9, coe_sl_denom]
    simp [ModularGroup.S]
  unfold Afun
  rw [h2, h13, h26, h1, hS, hS, hS, hS]
  simp only [coe_scaleH]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp [hz, I_ne_zero, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]
  ring

private lemma Jfun_W26 (z : ℍ) : Jfun (W26 • z) = Jfun z := by
  unfold Jfun; rw [Afun_W26]

private def W2_26 : GL (Fin 2) ℝ := mkGLPos 2 (-1) 26 (-12) (by norm_num)

private lemma Afun_W2_26 (z : ℍ) : Afun (W2_26 • z) = (Afun z)⁻¹ := by
  let a1 : SL(2, ℤ) := mkSL (1, -1, 13, -12) (by decide)
  let a2 : SL(2, ℤ) := mkSL (2, -1, 13, -6) (by decide)
  let a13 : SL(2, ℤ) := mkSL (1, -13, 1, -12) (by decide)
  let a26 : SL(2, ℤ) := mkSL (2, -13, 1, -6) (by decide)
  have hw1 : a1 = wordSL [.Si, .T (-13), .S, .T (-1)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw2 : a2 = wordSL [.Si, .T (-6), .Si, .T (2), .Si] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw13 : a13 = wordSL [.T (1), .S, .T (-12)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw26 : a26 = wordSL [.T (2), .S, .T (-6)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have heps : epsHom a2 * epsHom a13 = epsHom a1 * epsHom a26 := by
    rw [hw1, hw2, hw13, hw26, eps_wordSL, eps_wordSL, eps_wordSL, eps_wordSL,
      ← zeta12_pow_zmod, ← zeta12_pow_zmod]
    congr 2
  have hW : ((W2_26 • z : ℍ) : ℂ) = (2 * (z : ℂ) - 1) / (26 * (z : ℂ) - 12) := by
    rw [W2_26, coe_mkGLPos_smul]; push_cast; ring
  have hden0 : (26 * (z : ℂ) - 12) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
    linarith [z.im_pos]
  have hden13 : (13 * (z : ℂ) - 6) ≠ 0 := by
    intro h
    have : 26 * (z : ℂ) - 12 = 2 * (13 * (z : ℂ) - 6) := by ring
    exact hden0 (by rw [this, h, mul_zero])
  have h1 : W2_26 • z = a1 • scaleH 2 (by decide) z := by
    ext
    rw [hW, coe_sl_smul, coe_scaleH]
    simp only [a1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h2 : scaleH 2 (by decide) (W2_26 • z) = a2 • z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul]
    simp only [a2, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have h13 : scaleH 13 (by decide) (W2_26 • z) = a13 • scaleH 26 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a13, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden0 using 1; ring)]
    ring
  have h26 : scaleH 26 (by decide) (W2_26 • z) = a26 • scaleH 13 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a26, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have hd1 : UpperHalfPlane.denom a1 (scaleH 2 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a1, mkSL_10, mkSL_11]; push_cast; ring
  have hd2 : UpperHalfPlane.denom a2 z = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom]; simp only [a2, mkSL_10, mkSL_11]; push_cast; ring
  have hd13 : UpperHalfPlane.denom a13 (scaleH 26 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a13, mkSL_10, mkSL_11]; push_cast; ring
  have hd26 : UpperHalfPlane.denom a26 (scaleH 13 (by decide) z) = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a26, mkSL_10, mkSL_11]; push_cast; ring
  unfold Afun
  rw [h2, h13, h26, h1, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq,
    hd1, hd2, hd13, hd26]
  have he1 : epsFun a1 ≠ 0 := eps_ne_zero a1
  have he26 : epsFun a26 ≠ 0 := eps_ne_zero a26
  have heps' : epsFun a2 * epsFun a13 = epsFun a1 * epsFun a26 := heps
  have hnum_rew :
      epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z)) =
      (epsFun a1 * epsFun a26) * ((13 * (z : ℂ) - 6) * (26 * (z : ℂ) - 12) *
        (eta2 z * eta2 (scaleH 26 (by decide) z))) := by
    rw [← heps']; ring
  have hL : (epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z))) /
      (epsFun a1 * (26 * (z : ℂ) - 12) * eta2 (scaleH 2 (by decide) z) *
        (epsFun a26 * (13 * (z : ℂ) - 6) * eta2 (scaleH 13 (by decide) z))) =
      (eta2 z * eta2 (scaleH 26 (by decide) z)) /
      (eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z)) := by
    rw [hnum_rew]
    field_simp [hden0, hden13, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 2 (by decide) z),
      eta2_ne_zero (scaleH 13 (by decide) z), eta2_ne_zero (scaleH 26 (by decide) z)]
    rw [div_self (by convert hden0 using 1; ring)]
  rw [hL, inv_div]

private lemma Jfun_W2_26 (z : ℍ) : Jfun (W2_26 • z) = Jfun z := by
  unfold Jfun
  rw [Afun_W2_26, inv_inv]
  ring

private def W2_130 : GL (Fin 2) ℝ := mkGLPos 16 (-1) 130 (-8) (by norm_num)
private def W5_130 : GL (Fin 2) ℝ := mkGLPos 5 (-1) 130 (-25) (by norm_num)
private def W130 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 130 0 (by norm_num)

private lemma Ffun_W130 (z : ℍ) : Ffun (W130 • z) = Ffun z := by
  have h1 : W130 • z = W26 • scaleH 5 (by decide) z := by
    ext
    rw [W130, W26, coe_mkGLPos_smul, coe_mkGLPos_smul, coe_scaleH]
    push_cast; ring
  have h5 : scaleH 5 (by decide) (W130 • z) = W26 • z := by
    ext
    rw [coe_scaleH, W130, W26, coe_mkGLPos_smul, coe_mkGLPos_smul]
    push_cast
    have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
    field_simp [hz]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_W26, Jfun_W26]
  ring

private lemma Ffun_W5_130 (z : ℍ) : Ffun (W5_130 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (1, -1, 26, -25) (by decide)
  let g5 : SL(2, ℤ) := mkSL (5, -1, 26, -5) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg5 : g5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g5, mkSL_10]
  have h1 : W5_130 • z = g1 • scaleH 5 (by decide) z := by
    ext
    rw [W5_130, coe_mkGLPos_smul, coe_sl_smul, coe_scaleH]
    simp only [g1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h5 : scaleH 5 (by decide) (W5_130 • z) = g5 • z := by
    have hden0 : (130 * (z : ℂ) + -25) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hden5 : (26 * (z : ℂ) + -5) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    ext
    rw [coe_scaleH, W5_130, coe_mkGLPos_smul, coe_sl_smul]
    simp only [g5, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 hden5]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_Gamma0_26_invariant hg1, Jfun_Gamma0_26_invariant hg5]
  ring

private lemma Ffun_W2_130 (z : ℍ) : Ffun (W2_130 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (-83, 7, -676, 57) (by decide)
  let g5 : SL(2, ℤ) := mkSL (-31, 3, -52, 5) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg5 : g5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g5, mkSL_10]
  have h1 : W2_130 • z = g1 • (W2_26 • z) := by
    change W2_130 • z = (mapGL ℝ g1) • (W2_26 • z)
    rw [← mul_smul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W2_130, W2_26, g1, mkGLPos, mkSL_00, mkSL_01, mkSL_10, mkSL_11, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix] <;> norm_num
  have h5 : scaleH 5 (by decide) (W2_130 • z) = g5 • (W2_26 • scaleH 5 (by decide) z) := by
    let w : ℍ := W2_26 • scaleH 5 (by decide) z
    have hdenA : (130 * (z : ℂ) + -8) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hdenB : (26 * (5 * (z : ℂ)) - 12) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hinner : (w : ℂ) = (2 * (5 * (z : ℂ)) - 1) / (26 * (5 * (z : ℂ)) - 12) := by
      dsimp [w]; rw [W2_26, coe_mkGLPos_smul, coe_scaleH]; push_cast; ring
    have hdenC : (-(52 : ℂ) * ((2 * (5 * (z : ℂ)) - 1) / (26 * (5 * (z : ℂ)) - 12)) + 5) ≠ 0 := by
      have h : UpperHalfPlane.denom g5 w ≠ 0 := UpperHalfPlane.denom_ne_zero (mapGL ℝ g5) w
      rw [coe_sl_denom, hinner] at h
      simp only [g5, mkSL_10, mkSL_11] at h
      push_cast at h
      exact h
    ext
    change ((scaleH 5 (by decide) (W2_130 • z) : ℍ) : ℂ) = ((g5 • w : ℍ) : ℂ)
    rw [coe_scaleH, W2_130, coe_mkGLPos_smul, coe_sl_smul, hinner]
    simp only [g5, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hdenA hdenC]
    set D : ℂ := 26 * (5 * (z : ℂ)) - 12
    field_simp [hdenB]
    dsimp [D]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_Gamma0_26_invariant hg1, Jfun_W2_26, Jfun_Gamma0_26_invariant hg5, Jfun_W2_26]

private lemma smul_scale_pos {c : ℝ} (hc : 0 < c) (M N : GL (Fin 2) ℝ)
    (hMN : ∀ i j, (M : Matrix (Fin 2) (Fin 2) ℝ) i j = c * (N : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (hM : 0 < M.det.val) (hN : 0 < N.det.val) (z : ℍ) :
    M • z = N • z := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hM, UpperHalfPlane.coe_smul_of_det_pos hN]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hMN]
  push_cast
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hd : ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero N z
  have hd' : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := by
    have : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
        (c : ℂ) * (((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
          ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hc' hd
  field_simp [hc', hd, hd']

/-! General squarefree cusp decomposition for `Gamma0 130`:
For any `m ∣ 130`, we have an Atkin-Lehner matrix `W_m = B_m * diag(m, 1)` with `B_m ∈ SL(2, ℤ)`
such that `Ffun (W_m • z) = Ffun z`. -/

private structure ALData (m : ℕ) where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  hdet : (m : ℤ) * x * w - ((130 / m : ℕ) : ℤ) * y * z = 1
  W : GL (Fin 2) ℝ
  hW_det : 0 < W.det.val
  hW_eq : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(m : ℝ) * x, (y : ℝ); (130 : ℝ) * z, (m : ℝ) * w]
  hF_inv : ∀ τ : ℍ, Ffun (W • τ) = Ffun τ

private def alDataOfDiv (m : ℕ) (hm : m ∣ 130) : ALData m :=
  if h1 : m = 1 then
    h1 ▸ {
      x := 1, y := 0, z := 0, w := 1, hdet := by decide,
      W := 1, hW_det := by simp,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp,
      hF_inv := fun τ => by simp
    }
  else if h2 : m = 2 then
    h2 ▸ {
      x := 8, y := -1, z := 1, w := -4, hdet := by decide,
      W := W2_130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W2_130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W2_130
    }
  else if h5 : m = 5 then
    h5 ▸ {
      x := 1, y := -1, z := 1, w := -5, hdet := by decide,
      W := W5_130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W5_130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W5_130
    }
  else if h10 : m = 10 then
    h10 ▸ {
      x := -5, y := 9, z := -3, w := 7, hdet := by decide,
      W := W2_130 * W5_130,
      hW_det := by
        rw [map_mul, Units.val_mul]
        exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _),
      hW_eq := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [W2_130, W5_130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      hF_inv := fun τ => by rw [mul_smul, Ffun_W2_130, Ffun_W5_130]
    }
  else if h13 : m = 13 then
    h13 ▸ {
      x := 9, y := 5, z := 7, w := 3, hdet := by decide,
      W := mkGLPos 117 5 910 39 (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W2_130 * W5_130 * W130) • τ =
            mkGLPos 117 5 910 39 (by norm_num) • τ := by
          refine smul_scale_pos (c := 10) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_130, W5_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _))
              (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, mul_smul, Ffun_W2_130, Ffun_W5_130, Ffun_W130]
    }
  else if h26 : m = 26 then
    h26 ▸ {
      x := -1, y := -1, z := -5, w := -1, hdet := by decide,
      W := mkGLPos (-26) (-1) (-650) (-26) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W5_130 * W130) • τ = mkGLPos (-26) (-1) (-650) (-26) (by norm_num) • τ := by
          refine smul_scale_pos (c := 5) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W5_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W5_130, Ffun_W130]
    }
  else if h65 : m = 65 then
    h65 ▸ {
      x := -1, y := -8, z := -4, w := -1, hdet := by decide,
      W := mkGLPos (-65) (-8) (-520) (-65) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W2_130 * W130) • τ = mkGLPos (-65) (-8) (-520) (-65) (by norm_num) • τ := by
          refine smul_scale_pos (c := 2) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W2_130, Ffun_W130]
    }
  else if h130 : m = 130 then
    h130 ▸ {
      x := 0, y := -1, z := 1, w := 0, hdet := by decide,
      W := W130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W130
    }
  else
    False.elim (by
      have : m ∈ ({1, 2, 5, 10, 13, 26, 65, 130} : Finset ℕ) := by
        have hle : m ≤ 130 := Nat.le_of_dvd (by decide) hm
        interval_cases m <;> simp_all
      simp_all)

private lemma exists_cusp_decomp_130 (g : SL(2, ℤ)) :
    ∃ (γ₀ : SL(2, ℤ)) (W U : GL (Fin 2) ℝ),
      γ₀ ∈ Gamma0 130 ∧
      (∀ τ : ℍ, Ffun (W • τ) = Ffun τ) ∧
      0 < U.det.val ∧ U 1 0 = 0 ∧
      mapGL ℝ g = mapGL ℝ γ₀ * W * U := by
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let e : ℕ := Int.gcd c 130
  have he_dvd130 : e ∣ 130 := Nat.gcd_dvd_right _ _
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd130 (by decide)
  let m : ℕ := 130 / e
  have hm_dvd130 : m ∣ 130 := Nat.div_dvd_of_dvd he_dvd130
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd130 (by decide)
  have hem : e * m = 130 := Nat.mul_div_cancel' he_dvd130
  have h130divm : 130 / m = e := by rw [← hem, Nat.mul_div_cancel _ hm_pos]
  have hcop_em : Nat.Coprime e m := by
    have hle : e ≤ 130 := Nat.le_of_dvd (by decide) he_dvd130
    have hcop_all : ∀ k ≤ 130, k ∣ 130 → Nat.Coprime k (130 / k) := by decide
    exact hcop_all e hle he_dvd130
  have he_dvdc : (e : ℤ) ∣ c := Int.gcd_dvd_left c 130
  have hcop_cm : IsCoprime c (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc_gcd : Nat.gcd (c.natAbs) m = 1 := by
      rcases he_dvdc with ⟨c', hc'⟩
      have hc'abs : c.natAbs = e * c'.natAbs := by
        rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
      have hcop_c'm : Nat.Coprime c'.natAbs m := by
        have hg1 : Nat.gcd (e * c'.natAbs) (e * m) = e := by
          rw [← hc'abs, hem]; exact rfl
        rw [Nat.gcd_mul_left] at hg1
        have : Nat.gcd c'.natAbs m = 1 := by
          have := Nat.eq_of_mul_eq_mul_left he_pos (hg1.trans (mul_one e).symm)
          exact this
        exact this
      rw [hc'abs]
      exact hcop_em.mul_left hcop_c'm
    simpa [Int.gcd] using hc_gcd
  obtain ⟨u, v, huv⟩ := hcop_cm
  let k : ℤ := -d * u
  have hmk : (m : ℤ) ∣ c * k + d := by
    refine ⟨d * v, ?_⟩
    dsimp [k]
    linear_combination -d * huv
  let al := alDataOfDiv m hm_dvd130
  have hBdet : al.x * ((m : ℤ) * al.w) - al.y * ((e : ℤ) * al.z) = 1 := by
    have h := al.hdet
    rw [h130divm] at h
    linear_combination h
  let B : SL(2, ℤ) := mkSL (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w) (by
    simpa [matDet] using hBdet)
  let γ₀ : SL(2, ℤ) := g * (ModularGroup.T ^ k) * B⁻¹
  have hγ₀_mem : γ₀ ∈ Gamma0 130 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmat : slToMat2Z γ₀ =
        matMul (matMul (slToMat2Z g) (1, k, 0, 1)) (matInv (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w)) := by
      rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, slToMat2Z_mkSL]
      have hTk : slToMat2Z (ModularGroup.T ^ k) = (1, k, 0, 1) := by
        simp [slToMat2Z, ModularGroup.coe_T_zpow]
      rw [hTk]
    have h10 : γ₀ 1 0 = c * ((m : ℤ) * al.w) - (c * k + d) * ((e : ℤ) * al.z) := by
      have := congr_arg (fun p => p.2.2.1) hmat
      simp only [slToMat2Z, matMul, matInv, c, d] at this
      linear_combination this
    rw [h10]
    rcases he_dvdc with ⟨c', hc'⟩
    rcases hmk with ⟨q, hq⟩
    have hemZ : (e : ℤ) * (m : ℤ) = 130 := by exact_mod_cast hem
    refine ⟨c' * al.w - q * al.z, ?_⟩
    rw [hq, hc']
    linear_combination (c' * al.w - q * al.z) * hemZ
  let U : GL (Fin 2) ℝ := mkGLPos ((m : ℝ)⁻¹) (-(k : ℝ) * (m : ℝ)⁻¹) 0 1 (by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    simp [hmR])
  refine ⟨γ₀, al.W, U, hγ₀_mem, al.hF_inv, mkGLPos_det _ _ _ _ _, by simp [U, mkGLPos], ?_⟩
  have hBmul : mapGL ℝ B = al.W * mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) := by
    apply Units.ext
    ext i j
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hemR : (e : ℝ) * (m : ℝ) = 130 := by exact_mod_cast hem
    fin_cases i <;> fin_cases j <;>
      simp [B, mkSL_00, mkSL_01, mkSL_10, mkSL_11, al.hW_eq, mkGLPos, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    · field_simp [hmR]
    · field_simp [hmR]; rw [← hemR]; ring
  have hUeq : mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) *
      mapGL ℝ (ModularGroup.T ^ (-k)) = U := by
    have hTmat : ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, -(k : ℝ); 0, 1] := by
      set M : SL(2, ℤ) := ModularGroup.T ^ (-k)
      have hT : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -k; 0, 1] :=
        ModularGroup.coe_T_zpow (-k)
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hT]
    apply Units.ext
    ext i j
    change (((mkGLPos ((m : ℝ)⁻¹) 0 0 1 _ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hTmat]
    fin_cases i <;> fin_cases j <;>
      simp [U, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hgeq : g = γ₀ * B * (ModularGroup.T ^ (-k)) := by
    dsimp [γ₀]
    rw [mul_assoc (g * ModularGroup.T ^ k), inv_mul_cancel, mul_one, mul_assoc,
      ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  calc mapGL ℝ g
      = mapGL ℝ (γ₀ * B * (ModularGroup.T ^ (-k))) := by rw [← hgeq]
    _ = mapGL ℝ γ₀ * (mapGL ℝ B * mapGL ℝ (ModularGroup.T ^ (-k))) := by
        simp [map_mul, mul_assoc]
    _ = mapGL ℝ γ₀ * al.W * U := by
        rw [hBmul, mul_assoc, hUeq, mul_assoc]

/-! ### Section 5: Exact q-expansion cancellation via truncated `List ℤ` polynomials -/

private def evalPoly (cs : List ℤ) (q : ℂ) : ℂ :=
  match cs with
  | [] => 0
  | c :: rest => (c : ℂ) + q * evalPoly rest q

private def addPoly : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addPoly as bs

private def negPoly (a : List ℤ) : List ℤ := a.map (- ·)

private def subPoly (a b : List ℤ) : List ℤ := addPoly a (negPoly b)

private def scalePoly (k : ℤ) (a : List ℤ) : List ℤ := a.map (k * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => addPoly (scalePoly a b) (0 :: mulPoly as b)

private def shiftPoly (n : ℕ) (a : List ℤ) : List ℤ := List.replicate n 0 ++ a

private def addPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (addPoly a b).take N
private def subPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (subPoly a b).take N
private def scalePolyN (N : ℕ) (k : ℤ) (a : List ℤ) : List ℤ := (scalePoly k a).take N
private def shiftPolyN (N : ℕ) (n : ℕ) (a : List ℤ) : List ℤ := (shiftPoly n a).take N
private def mulPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (mulPoly (a.take N) (b.take N)).take N

private def powPolyN (N : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => [1].take N
  | n + 1 => mulPolyN N a (powPolyN N a n)

private lemma evalPoly_add (a b : List ℤ) (q : ℂ) :
    evalPoly (addPoly a b) q = evalPoly a q + evalPoly b q := by
  induction a generalizing b with
  | nil => simp [addPoly, evalPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [addPoly, evalPoly]
    | cons y ys =>
      simp [addPoly, evalPoly, ih]
      ring

private lemma evalPoly_neg (a : List ℤ) (q : ℂ) :
    evalPoly (negPoly a) q = -evalPoly a q := by
  induction a with
  | nil => simp [negPoly, evalPoly]
  | cons x xs ih =>
    simp only [negPoly, List.map_cons, evalPoly, Int.cast_neg]
    rw [← negPoly, ih]
    ring

private lemma evalPoly_sub (a b : List ℤ) (q : ℂ) :
    evalPoly (subPoly a b) q = evalPoly a q - evalPoly b q := by
  rw [subPoly, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

private lemma evalPoly_scale (k : ℤ) (a : List ℤ) (q : ℂ) :
    evalPoly (scalePoly k a) q = (k : ℂ) * evalPoly a q := by
  induction a with
  | nil => simp [scalePoly, evalPoly]
  | cons x xs ih =>
    simp only [scalePoly, List.map_cons, evalPoly, Int.cast_mul]
    rw [← scalePoly, ih]
    ring

private lemma evalPoly_mul (a b : List ℤ) (q : ℂ) :
    evalPoly (mulPoly a b) q = evalPoly a q * evalPoly b q := by
  induction a with
  | nil => simp [mulPoly, evalPoly]
  | cons x xs ih =>
    simp [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, ih]
    ring

private lemma evalPoly_shift (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly (shiftPoly n a) q = q ^ n * evalPoly a q := by
  induction n with
  | zero => simp [shiftPoly]
  | succ k ih =>
    simp only [shiftPoly, List.replicate_succ, List.cons_append, evalPoly, Int.cast_zero, zero_add]
    rw [← shiftPoly, ih, pow_succ']
    ring

private lemma evalPoly_split (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly a q = evalPoly (a.take n) q + q ^ n * evalPoly (a.drop n) q := by
  induction n generalizing a with
  | zero => simp [evalPoly]
  | succ k ih =>
    cases a with
    | nil => simp [evalPoly]
    | cons x xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, evalPoly]
      rw [ih xs]
      ring

private lemma evalPoly_zero_of_all_zero {l : List ℤ} (h : l.all (· == 0) = true) (q : ℂ) :
    evalPoly l q = 0 := by
  induction l with
  | nil => simp [evalPoly]
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalPoly, h.1, ih h.2]

private lemma evalPoly_bound (cs : List ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖evalPoly cs q‖ ≤ C := by
  induction cs with
  | nil => exact ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  | cons c rest ih =>
    obtain ⟨C, hC, hrest⟩ := ih
    refine ⟨|(c : ℝ)| + C, by positivity, fun q hq => ?_⟩
    simp only [evalPoly]
    calc ‖(c : ℂ) + q * evalPoly rest q‖
        ≤ ‖(c : ℂ)‖ + ‖q * evalPoly rest q‖ := norm_add_le _ _
      _ = |(c : ℝ)| + ‖q‖ * ‖evalPoly rest q‖ := by simp [norm_mul]
      _ ≤ |(c : ℝ)| + 1 * C := by gcongr; exact hrest q hq
      _ = |(c : ℝ)| + C := by ring

private def PolyApprox (N : ℕ) (f : ℂ → ℂ) (cs : List ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q - evalPoly cs q‖ ≤ C * ‖q‖ ^ N

private lemma polyApprox_bound {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q‖ ≤ B := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cp, hCp, hp⟩ := evalPoly_bound cs
  refine ⟨Cp + C, by positivity, fun q hq => ?_⟩
  have h1 : ‖f q‖ ≤ ‖evalPoly cs q‖ + ‖f q - evalPoly cs q‖ := by
    simpa using norm_add_le (evalPoly cs q) (f q - evalPoly cs q)
  have hqN : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  have h2 := hf q hq
  have h3 := hp q hq
  nlinarith

private lemma polyApprox_take {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    PolyApprox N f (cs.take N) := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound (cs.drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hsp : f q - evalPoly (cs.take N) q = (f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q := by
    rw [evalPoly_split N cs q]; ring
  rw [hsp]
  calc ‖(f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q‖
      ≤ ‖f q - evalPoly cs q‖ + ‖q ^ N * evalPoly (cs.drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly cs q‖ + ‖q‖ ^ N * ‖evalPoly (cs.drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_self (N : ℕ) (cs : List ℤ) :
    PolyApprox N (evalPoly cs) (cs.take N) :=
  polyApprox_take ⟨0, le_rfl, fun q _ => by simp⟩

private lemma polyApprox_congr {N : ℕ} {f : ℂ → ℂ} {a b : List ℤ}
    (h : PolyApprox N f a) (hab : ((subPoly a b).take N).all (· == 0) = true) :
    PolyApprox N f b := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound ((subPoly a b).drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hdiff : evalPoly a q - evalPoly b q = q ^ N * evalPoly ((subPoly a b).drop N) q := by
    rw [← evalPoly_sub, evalPoly_split N (subPoly a b) q, evalPoly_zero_of_all_zero hab q, zero_add]
  have hrew : f q - evalPoly b q = (f q - evalPoly a q) + (evalPoly a q - evalPoly b q) := by ring
  rw [hrew, hdiff]
  calc ‖(f q - evalPoly a q) + q ^ N * evalPoly ((subPoly a b).drop N) q‖
      ≤ ‖f q - evalPoly a q‖ + ‖q ^ N * evalPoly ((subPoly a b).drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly a q‖ + ‖q‖ ^ N * ‖evalPoly ((subPoly a b).drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_add {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q + g q) (addPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_add]
  have hrew : f q + g q - (evalPoly a q + evalPoly b q) = (f q - evalPoly a q) + (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) + (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_add_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_sub {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q - g q) (subPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_sub]
  have hrew : f q - g q - (evalPoly a q - evalPoly b q) = (f q - evalPoly a q) - (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) - (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_sub_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_scale {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℤ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => (k : ℂ) * f q) (scalePolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨|(k : ℝ)| * C, by positivity, fun q hq => ?_⟩
  rw [evalPoly_scale, ← mul_sub, norm_mul]
  have hk : ‖(k : ℂ)‖ = |(k : ℝ)| := by simp
  rw [hk]
  calc |(k : ℝ)| * ‖f q - evalPoly a q‖ ≤ |(k : ℝ)| * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = (|(k : ℝ)| * C) * ‖q‖ ^ N := by ring

private lemma polyApprox_shift {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℕ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => q ^ k * f q) (shiftPolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun q hq => ?_⟩
  rw [evalPoly_shift, ← mul_sub, norm_mul, norm_pow]
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  calc ‖q‖ ^ k * ‖f q - evalPoly a q‖ ≤ 1 * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = C * ‖q‖ ^ N := one_mul _

private lemma polyApprox_mul {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q * g q) (mulPolyN N a b) := by
  have hf' := polyApprox_take hf
  have hg' := polyApprox_take hg
  apply polyApprox_take
  obtain ⟨Bf, hBf, hbf⟩ := polyApprox_bound hf'
  obtain ⟨C1, hC1, h1⟩ := hf'
  obtain ⟨C2, hC2, h2⟩ := hg'
  obtain ⟨Bb, hBb, hbb⟩ := evalPoly_bound (b.take N)
  refine ⟨C1 * Bb + Bf * C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_mul]
  have hrew : f q * g q - evalPoly (a.take N) q * evalPoly (b.take N) q =
      (f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
      f q * (g q - evalPoly (b.take N) q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
          f q * (g q - evalPoly (b.take N) q)‖
      ≤ ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q‖ +
        ‖f q * (g q - evalPoly (b.take N) q)‖ := norm_add_le _ _
    _ = ‖f q - evalPoly (a.take N) q‖ * ‖evalPoly (b.take N) q‖ +
        ‖f q‖ * ‖g q - evalPoly (b.take N) q‖ := by rw [norm_mul, norm_mul]
    _ ≤ (C1 * ‖q‖ ^ N) * Bb + Bf * (C2 * ‖q‖ ^ N) := by
        gcongr; exact h1 q hq; exact hbb q hq; exact hbf q hq; exact h2 q hq
    _ = (C1 * Bb + Bf * C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_pow {N : ℕ} {f : ℂ → ℂ} {a : List ℤ}
    (hf : PolyApprox N f a) (m : ℕ) :
    PolyApprox N (fun q => f q ^ m) (powPolyN N a m) := by
  induction m with
  | zero =>
    simpa [powPolyN, evalPoly] using polyApprox_self N [1]
  | succ k ih =>
    simpa [powPolyN, pow_succ'] using polyApprox_mul hf ih

private def oneAddQk (k : ℕ) : List ℤ := addPoly [1] (shiftPoly k [1])

private lemma evalPoly_oneAddQk (k : ℕ) (q : ℂ) :
    evalPoly (oneAddQk k) q = 1 + q ^ k := by
  simp [oneAddQk, evalPoly_add, evalPoly_shift, evalPoly]

private def P30Trunc : List ℤ := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11504, 14126]

private lemma polyApprox_P30 :
    PolyApprox 31 (fun q => ∏ k ∈ Finset.range 30,
      if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2) P30Trunc := by
  have hstep {f : ℂ → ℂ} {a b : List ℤ} (k : ℕ) (hf : PolyApprox 31 f a)
      (hchk : ((subPoly (mulPolyN 31 a (powPolyN 31 (oneAddQk k) 2)) b).take 31).all (· == 0) = true) :
      PolyApprox 31 (fun q => f q * (1 + q ^ k) ^ 2) b := by
    have hfac : PolyApprox 31 (fun q => (1 + q ^ k) ^ 2) (powPolyN 31 (oneAddQk k) 2) :=
      polyApprox_pow ⟨0, le_rfl, fun q _ => by simp [evalPoly_oneAddQk]⟩ 2
    exact polyApprox_congr (polyApprox_mul hf hfac) hchk
  have h0 : PolyApprox 31 (fun _ => (1 : ℂ)) [1] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have h1 := hstep 1 h0 (b := [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h2 := hstep 2 h1 (b := [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h3 := hstep 3 h2 (b := [1, 2, 3, 6, 7, 8, 10, 8, 7, 6, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h4 := hstep 4 h3 (b := [1, 2, 3, 6, 9, 12, 16, 20, 22, 24, 26, 24, 22, 20, 16, 12, 9, 6, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h5 := hstep 5 h4 (b := [1, 2, 3, 6, 9, 14, 20, 26, 34, 42, 51, 58, 65, 70, 73, 76, 73, 70, 65, 58, 51, 42, 34, 26, 20, 14, 9, 6, 3, 2, 1]) (by decide)
  have h6 := hstep 6 h5 (b := [1, 2, 3, 6, 9, 14, 22, 30, 40, 54, 69, 86, 106, 124, 144, 166, 184, 200, 215, 224, 231, 236, 231, 224, 215, 200, 184, 166, 144, 124, 106]) (by decide)
  have h7 := hstep 7 h6 (b := [1, 2, 3, 6, 9, 14, 22, 32, 44, 60, 81, 104, 134, 168, 205, 248, 295, 344, 396, 450, 501, 554, 603, 646, 684, 716, 738, 752, 760, 752, 738]) (by decide)
  have h8 := hstep 8 h7 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 64, 87, 116, 152, 196, 249, 312, 384, 466, 561, 664, 778, 904, 1035, 1174, 1318, 1464, 1611, 1756, 1896, 2028, 2149]) (by decide)
  have h9 := hstep 9 h8 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 91, 122, 164, 214, 277, 356, 448, 558, 690, 840, 1013, 1214, 1436, 1686, 1964, 2264, 2589, 2942, 3311, 3700, 4109]) (by decide)
  have h10 := hstep 10 h9 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 126, 170, 226, 295, 384, 492, 622, 782, 972, 1196, 1460, 1767, 2120, 2527, 2990, 3507, 4090, 4737, 5446, 6226]) (by decide)
  have h11 := hstep 11 h10 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 174, 232, 307, 402, 520, 666, 846, 1064, 1328, 1646, 2020, 2462, 2982, 3586, 4284, 5088, 6003, 7042, 8216]) (by decide)
  have h12 := hstep 12 h11 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 313, 414, 538, 694, 890, 1128, 1420, 1778, 2206, 2718, 3331, 4052, 4901, 5898, 7052, 8388, 9930]) (by decide)
  -- k = 13 skipped (13 ∣ 13)
  have h14 := hstep 14 h12 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 418, 544, 706, 908, 1156, 1464, 1842, 2298, 2850, 3517, 4308, 5253, 6370, 7679, 9218, 11009]) (by decide)
  have h15 := hstep 15 h14 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 548, 712, 920, 1174, 1492, 1886, 2362, 2942, 3649, 4494, 5509, 6722, 8151, 9848, 11846]) (by decide)
  have h16 := hstep 16 h15 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 716, 926, 1186, 1510, 1914, 2406, 3006, 3741, 4626, 5695, 6978, 8503, 10320, 12476]) (by decide)
  have h17 := hstep 17 h16 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 930, 1192, 1522, 1932, 2434, 3050, 3805, 4718, 5827, 7164, 8759, 10672, 12948]) (by decide)
  have h18 := hstep 18 h17 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1196, 1528, 1944, 2452, 3078, 3849, 4782, 5919, 7296, 8945, 10928, 13300]) (by decide)
  have h19 := hstep 19 h18 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1532, 1950, 2464, 3096, 3877, 4826, 5983, 7388, 9077, 11114, 13556]) (by decide)
  have h20 := hstep 20 h19 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1954, 2470, 3108, 3895, 4854, 6027, 7452, 9169, 11246, 13742]) (by decide)
  have h21 := hstep 21 h20 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2474, 3114, 3907, 4872, 6055, 7496, 9233, 11338, 13874]) (by decide)
  have h22 := hstep 22 h21 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3118, 3913, 4884, 6073, 7524, 9277, 11402, 13966]) (by decide)
  have h23 := hstep 23 h22 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3917, 4890, 6085, 7542, 9305, 11446, 14030]) (by decide)
  have h24 := hstep 24 h23 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4894, 6091, 7554, 9323, 11474, 14074]) (by decide)
  have h25 := hstep 25 h24 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7560, 9335, 11492, 14102]) (by decide)
  -- k = 26 skipped (13 ∣ 26)
  have h27 := hstep 27 h25 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9339, 11498, 14114]) (by decide)
  have h28 := hstep 28 h27 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11502, 14120]) (by decide)
  have h29 := hstep 29 h28 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11504, 14124]) (by decide)
  have h30 := hstep 30 h29 (b := P30Trunc) (by decide)
  convert h30 using 1
  ext q
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    show ¬ (13 ∣ 1) by decide, show ¬ (13 ∣ 2) by decide, show ¬ (13 ∣ 3) by decide,
    show ¬ (13 ∣ 4) by decide, show ¬ (13 ∣ 5) by decide, show ¬ (13 ∣ 6) by decide,
    show ¬ (13 ∣ 7) by decide, show ¬ (13 ∣ 8) by decide, show ¬ (13 ∣ 9) by decide,
    show ¬ (13 ∣ 10) by decide, show ¬ (13 ∣ 11) by decide, show ¬ (13 ∣ 12) by decide,
    show (13 ∣ 13) by decide, show ¬ (13 ∣ 14) by decide, show ¬ (13 ∣ 15) by decide,
    show ¬ (13 ∣ 16) by decide, show ¬ (13 ∣ 17) by decide, show ¬ (13 ∣ 18) by decide,
    show ¬ (13 ∣ 19) by decide, show ¬ (13 ∣ 20) by decide, show ¬ (13 ∣ 21) by decide,
    show ¬ (13 ∣ 22) by decide, show ¬ (13 ∣ 23) by decide, show ¬ (13 ∣ 24) by decide,
    show ¬ (13 ∣ 25) by decide, show (13 ∣ 26) by decide, show ¬ (13 ∣ 27) by decide,
    show ¬ (13 ∣ 28) by decide, show ¬ (13 ∣ 29) by decide, show ¬ (13 ∣ 30) by decide,
    ↓reduceIte]

private def Q29Poly : List ℤ := [1, -2, 1, -2, 4, -4, 5, -6, 9, -12, 13, -16, 21, -24, 25, -34, 42, -46, 54, -64, 78, -88, 98, -116, 139, -158, 178, -212, 242]

private def J1Poly31 : List ℤ := [1, 0, 4, 4, 10, 12, 26, 28, 51, 60, 102, 116, 189, 220, 336, 396, 575, 684, 974, 1152, 1588, 1892, 2554, 3032, 4017, 4780, 6234, 7404, 9519, 11292, 14368]

private def J5Poly31 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 10, 0, 0, 0, 0, 12, 0, 0, 0, 0, 26]

private def substPow5 : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: 0 :: 0 :: 0 :: substPow5 cs

private lemma evalPoly_substPow5 (a : List ℤ) (q : ℂ) :
    evalPoly (substPow5 a) q = evalPoly a (q ^ 5) := by
  induction a with
  | nil => simp [substPow5, evalPoly]
  | cons c cs ih =>
    simp [substPow5, evalPoly, ih]
    ring

private lemma P30_mul_Q29_check :
    ((subPoly (mulPolyN 29 P30Trunc Q29Poly) [1]).take 29).all (· == 0) = true := by decide

private lemma J1_match_check :
    ((subPoly (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly))
      J1Poly31).take 31).all (· == 0) = true := by decide

private lemma J5_match_check :
    ((subPoly (substPow5 J1Poly31) J5Poly31).take 31).all (· == 0) = true := by decide

private def evalTerms : List (ℤ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ → ℂ
  | [], _, _, _ => 0
  | (c, k, a, b) :: rest, q, S, P => (c : ℂ) * q ^ k * S ^ a * P ^ b + evalTerms rest q S P

private def phi4Terms : List (ℤ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 6, 0),
    (-20, 5, 5, 0),
    (-36, 4, 4, 1),
    (150, 10, 4, 0),
    (20, 3, 3, 2),
    (520, 9, 3, 1),
    (-500, 15, 3, 0),
    (20, 2, 2, 3),
    (924, 8, 2, 2),
    (-1880, 14, 2, 1),
    (625, 20, 2, 0),
    (520, 7, 1, 3),
    (-1380, 13, 1, 2),
    (680, 19, 1, 1),
    (-1, 0, 0, 5),
    (90, 6, 0, 4),
    (-397, 12, 0, 3),
    (540, 18, 0, 2),
    (-196, 24, 0, 1)
  ]

private def S1Poly : List ℤ := [1, 0, 0, 0, 1, 0, 4, 4, 10, 12, 30, 28, 51, 60, 102, 120, 189, 220, 336, 396, 585, 684, 974, 1152, 1588, 1904, 2554, 3032, 4017, 4780, 6260]
private def S2Poly : List ℤ := [1, 0, 0, 0, 2, 0, 8, 8, 21, 24, 68, 64, 138, 176, 360, 472, 916, 1264, 2252, 3200, 5436, 7688, 12416, 17672, 27535, 39000, 58968, 82768, 122240, 170272, 246348]
private def S3Poly : List ℤ := [1, 0, 0, 0, 3, 0, 12, 12, 33, 36, 114, 108, 262, 348, 786, 1068, 2259, 3264, 6190, 9216, 16686, 24904, 43032, 65304, 109456, 166596, 272526, 414636, 664035, 1007616, 1584414]
private def S4Poly : List ℤ := [1, 0, 0, 0, 4, 0, 16, 16, 46, 48, 168, 160, 424, 576, 1392, 1920, 4297, 6352, 12608, 19264, 36604, 56464, 102480, 161728, 284730, 451888, 776360, 1234848, 2074820, 3296368, 5440056]
private def S5Poly : List ℤ := [1, 0, 0, 0, 5, 0, 20, 20, 60, 60, 230, 220, 625, 860, 2190, 3040, 7110, 10660, 21980, 34180, 67596, 106740, 201390, 326580, 596710, 974340, 1735200, 2844220, 4948680, 8112960, 13866814]
private def S6Poly : List ℤ := [1, 0, 0, 0, 6, 0, 24, 24, 75, 72, 300, 288, 866, 1200, 3192, 4440, 10779, 16320, 34796, 54816, 112206, 180344, 351384, 581472, 1094934, 1826064, 3347148, 5612016, 10041282, 16859712, 29633564]
private def R1Poly : List ℤ := [1, 0, 4, 4, 10, 12, 26, 28, 51, 60, 106, 116, 205, 236, 376, 448, 679, 812, 1194, 1432, 2054, 2460, 3462, 4156, 5701, 6904, 9258, 11224, 14853, 17964, 23494]
private def R2Poly : List ℤ := [1, 0, 8, 8, 36, 56, 148, 232, 506, 792, 1508, 2304, 4106, 6128, 10316, 15264, 24611, 35944, 56156, 81080, 123322, 176080, 262164, 370376, 541293, 757848, 1089620, 1512608, 2144632, 2952968, 4135760]
private def R3Poly : List ℤ := [1, 0, 12, 12, 78, 132, 430, 804, 2037, 3796, 8286, 15060, 29935, 52572, 97860, 166896, 295344, 490836, 835898, 1357692, 2241930, 3569584, 5746776, 8988672, 14165463, 21809724, 33742452, 51222000, 77984490, 116876604, 175438468]
private def R4Poly : List ℤ := [1, 0, 16, 16, 136, 240, 936, 1936, 5572, 11696, 28616, 58656, 129332, 255616, 524072, 998272, 1935898, 3565456, 6617192, 11824832, 21177604, 36851408, 64069728, 108907552, 184649450, 307436864, 510082976, 833781520, 1357435628, 2182577376, 3494419232]
private def R5Poly : List ℤ := [1, 0, 20, 20, 210, 380, 1730, 3820, 12295, 28140, 75794, 170260, 410385, 889260, 1983680, 4131744, 8689085, 17429180, 34962250, 67757920, 130719990, 245645060, 458540730, 838343300, 1521269765, 2714192192, 4805517390, 8389023960, 14534989135, 24883345820, 42293301226]
private def T1Poly : List ℤ := [1, 0, 0, 0, 6, 0, 24, 24, 75, 72, 300, 288, 866, 1200, 3192, 4440, 10779, 16320, 34796, 54816, 112206, 180344, 351384, 581472, 1094934, 1826064, 3347148, 5612016, 10041282, 16859712, 29633564]
private def T2Poly : List ℤ := [0, 0, 0, 0, 0, -20, 0, 0, 0, -100, 0, -400, -400, -1200, -1200, -4600, -4400, -12500, -17200, -43800, -60800, -142200, -213200, -439600, -683600, -1351920, -2134800, -4027800, -6531600, -11934200, -19486800]
private def M3Poly : List ℤ := [1, 0, 4, 4, 14, 12, 58, 60, 201, 284, 786, 1116, 2765, 4260, 9244, 14760, 30542, 49828, 97970, 163556, 309366, 518784, 952128, 1599928, 2858692, 4795532, 8397240, 14028996, 24146726, 40139640, 68073758]
private def T3Poly : List ℤ := [0, 0, 0, 0, -36, 0, -144, -144, -504, -432, -2088, -2160, -7236, -10224, -28296, -40176, -99540, -153360, -332784, -531360, -1099512, -1793808, -3526920, -5888016, -11137176, -18676224, -34276608, -57597408, -102912912, -172639152, -302300640]
private def T4Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 600, 0, 2400, 2400, 6900, 7200, 25200, 24000, 63600, 86400, 208800, 288000, 644550, 952800, 1891200, 2889600, 5490600]
private def M5Poly : List ℤ := [1, 0, 8, 8, 39, 56, 184, 268, 743, 1188, 2858, 4764, 10722, 18332, 38446, 66956, 133262, 232152, 444406, 773088, 1433459, 2482600, 4493492, 7732356, 13710840, 23420208, 40799380, 69093728, 118506048, 198873820, 336338068]
private def T5Poly : List ℤ := [0, 0, 0, 20, 0, 160, 160, 780, 1120, 3680, 5360, 14860, 23760, 57160, 95280, 214440, 366640, 768920, 1339120, 2665240, 4643040, 8888120, 15461760, 28669180, 49652000, 89869840, 154647120, 274216800, 468404160, 815987600, 1381874560]
private def M6Poly : List ℤ := [1, 0, 4, 4, 13, 12, 50, 52, 162, 228, 598, 848, 2006, 3056, 6338, 9944, 19652, 31304, 59016, 95864, 174390, 284144, 502454, 818836, 1410489, 2290424, 3865160, 6239084, 10344232, 16587088, 27081892]
private def T6Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 520, 0, 2080, 2080, 6760, 6240, 26000, 27040, 84240, 118560, 310960, 440960, 1043120, 1589120, 3295760, 5170880, 10219040, 16278080, 30688320, 49849280, 90682800, 147754880]
private def T7Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -500, 0, 0, 0, -1500, 0, -6000, -6000, -16500, -18000, -57000, -54000, -131000, -174000, -393000, -534000]
private def M8Poly : List ℤ := [1, 0, 12, 12, 80, 132, 462, 836, 2310, 4276, 10186, 18952, 41385, 76440, 157446, 289092, 569743, 1036736, 1976220, 3555488, 6591331, 11713516, 21209504, 37204336, 66011972, 114317264, 199244350, 340764008, 584575780, 987804912, 1670408514]
private def T8Poly : List ℤ := [0, 0, 20, 0, 240, 240, 1600, 2640, 9240, 16720, 46200, 85520, 203720, 379040, 827700, 1528800, 3148920, 5781840, 11394860, 20734720, 39524400, 71109760, 131826620, 234270320, 424190080, 744086720, 1320239440, 2286345280, 3984887000, 6815280160, 11691515600]
private def M9Poly : List ℤ := [1, 0, 8, 8, 38, 56, 172, 256, 663, 1056, 2392, 3928, 8380, 14024, 28112, 47776, 91237, 154704, 284596, 480152, 855762, 1432856, 2491936, 4135464, 7043723, 11583104, 19376308, 31549328, 51939278, 83708784, 135806956]
private def T9Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 924, 0, 7392, 7392, 35112, 51744, 158928, 236544, 612612, 975744, 2210208, 3629472, 7743120, 12958176, 25975488, 44145024, 84302988, 142946496, 262966704, 443660448, 790724088, 1323958944, 2302548864]
private def M10Poly : List ℤ := [1, 0, 4, 4, 12, 12, 42, 44, 124, 172, 422, 592, 1327, 1984, 3902, 5964, 11136, 17120, 30544, 47580, 82095, 127960, 215018, 334588, 548097, 848292, 1360388, 2088044, 3285553, 4996508, 7728586]
private def T10Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1880, 0, -7520, -7520, -22560, -22560, -78960, -82720, -233120, -323360, -793360, -1112960, -2494760, -3729920, -7335760, -11212320, -20935680]
private def T11Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 625, 0, 0, 0, 1250, 0, 5000, 5000, 13125, 15000, 42500]
private def M12Poly : List ℤ := [1, 0, 12, 12, 79, 132, 446, 820, 2173, 4036, 9226, 16996, 35555, 64316, 126784, 226084, 426332, 749652, 1367622, 2370496, 4207766, 7189192, 12464692, 20984732, 35635053, 59124824, 98533120, 161176164, 264066078, 426068480, 687268618]
private def T12Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 520, 0, 6240, 6240, 41080, 68640, 231920, 426400, 1129960, 2098720, 4797520, 8837920, 18488600, 33444320, 65927680, 117563680, 221692640, 389819040, 711163440, 1232657920, 2188038320, 3738379840, 6481639840, 10912060640]
private def M13Poly : List ℤ := [1, 0, 8, 8, 37, 56, 160, 244, 584, 924, 1942, 3108, 6175, 9956, 18742, 30552, 55090, 89428, 155760, 250756, 423212, 673460, 1107298, 1739188, 2794349, 4333132, 6822652, 10445532, 16158231, 24436712, 37209298]
private def T13Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1380, 0, -11040, -11040, -51060, -77280, -220800, -336720, -805920, -1275120, -2679960, -4289040, -8521500, -13739280, -25863960, -42161760, -76024200, -123410640]
private def M14Poly : List ℤ := [1, 0, 4, 4, 11, 12, 34, 36, 87, 116, 258, 348, 727, 1044, 1920, 2804, 4857, 7036, 11586, 16748, 26555, 38012, 58534, 83112, 124617, 175524, 257558, 359508, 518208, 717032, 1017580]
private def T14Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680, 0, 2720, 2720, 7480, 8160, 23120, 24480, 59160, 78880, 175440, 236640]
private def T15Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1730, -3820, -12295, -28140, -75794, -170260, -410385, -889260, -1983680, -4131744, -8689085, -17429180, -34962250, -67757920, -130719990, -245645060, -458540730, -838343300, -1521269765, -2714192192, -4805517390, -8389023960, -14534989135, -24883345820, -42293301226]
private def T16Poly : List ℤ := [0, 0, 0, 0, 0, 0, 90, 0, 1440, 1440, 12240, 21600, 84240, 174240, 501480, 1052640, 2575440, 5279040, 11639880, 23005440, 47166480, 89844480, 174230820, 320891040, 595547280, 1064234880, 1905984360, 3316626720, 5766275520, 9801679680, 16618450500]
private def T17Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -397, 0, -4764, -4764, -30966, -52404, -170710, -319188, -808689, -1507012, -3289542, -5978820, -11884195, -20871084, -38850420, -66257712, -117251568, -194861892, -331851506]
private def T18Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 540, 0, 4320, 4320, 19440, 30240, 79920, 125280, 273240, 427680, 814320, 1244160, 2217240]
private def T19Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -196, 0, -784, -784, -1960, -2352, -5096]
private def C1Poly : List ℤ := [-1, 0, 0, 0, -6, 0, -24, -24, -75, -72, -300, -288, -866, -1200, -3192, -4440, -10779, -16320, -34796, -54816, -112206, -180344, -351384, -581472, -1094934, -1826064, -3347148, -5612016, -10041282, -16859712, -29633564]
private def C2Poly : List ℤ := [-1, 0, 0, 0, -6, 20, -24, -24, -75, 28, -300, 112, -466, 0, -1992, 160, -6379, -3820, -17596, -11016, -51406, -38144, -138184, -141872, -411334, -474144, -1212348, -1584216, -3509682, -4925512, -10146764]
private def C3Poly : List ℤ := [-1, 0, 0, 0, 30, 20, 120, 120, 429, 460, 1788, 2272, 6770, 10224, 26304, 40336, 93161, 149540, 315188, 520344, 1048106, 1755664, 3388736, 5746144, 10725842, 18202080, 33064260, 56013192, 99403230, 167713640, 292153876]
private def C4Poly : List ℤ := [-1, 0, 0, 0, 30, 20, 120, 120, 429, 460, 1638, 2272, 6770, 10224, 25704, 40336, 90761, 147140, 308288, 513144, 1022906, 1731664, 3325136, 5659744, 10517042, 17914080, 32419710, 55060392, 97512030, 164824040, 286663276]
private def C5Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3220, -3722, -12588, -16990, -46936, -69576, -174104, -275879, -621780, -1030832, -2152096, -3620134, -7156456, -12136624, -23009436, -39134958, -71955760, -122227410, -219156408, -370892130, -651163560, -1095211284]
private def C6Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3740, -3722, -14668, -19070, -53696, -75816, -200104, -302919, -706020, -1149392, -2463056, -4061094, -8199576, -13725744, -26305196, -44305838, -82174800, -138505490, -249844728, -420741410, -741846360, -1242966164]
private def C7Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3740, -3722, -14668, -19070, -53696, -75816, -199604, -302919, -706020, -1149392, -2461556, -4061094, -8193576, -13719744, -26288696, -44287838, -82117800, -138451490, -249713728, -420567410, -741453360, -1242432164]
private def C8Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -9931, -20460, -49922, -100188, -222790, -432736, -903516, -1728404, -3451839, -6487860, -12544252, -23196276, -43585494, -79303336, -145546364, -260559016, -468477918, -826204520, -1458690930, -2536059008, -4405454410, -7556733520, -12933947764]
private def C9Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1062444, -1964948, -4064451, -7463604, -14754460, -26825748, -51328614, -92261512, -171521852, -304704040, -552780906, -969151016, -1721657634, -2979719456, -5196178498, -8880692464, -15236496628]
private def C10Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1060564, -1964948, -4056931, -7456084, -14731900, -26803188, -51249654, -92178792, -171288732, -304380680, -551987546, -968038056, -1719162874, -2975989536, -5188842738, -8869480144, -15215560948]
private def C11Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1060564, -1964948, -4056931, -7456084, -14731900, -26803188, -51250279, -92178792, -171288732, -304380680, -551988796, -968038056, -1719167874, -2975994536, -5188855863, -8869495144, -15215603448]
private def C12Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -716400, -1486964, -3094908, -6155651, -12253604, -23569820, -45291788, -84694599, -158106472, -288852412, -526073320, -941807836, -1679201496, -2951825794, -5164032856, -8927235703, -15351134984, -26127664088]
private def C13Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -715020, -1486964, -3083868, -6144611, -12202544, -23492540, -45070988, -84357879, -157300552, -287577292, -523393360, -937518796, -1670679996, -2938086514, -5138168896, -8885073943, -15275110784, -26004253448]
private def C14Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -715020, -1486964, -3083868, -6144611, -12202544, -23492540, -45071668, -84357879, -157303272, -287580012, -523400840, -937526956, -1670703116, -2938110994, -5138228056, -8885152823, -15275286224, -26004490088]
private def C15Poly : List ℤ := [0, 0, 0, 0, 0, 0, 90, 0, 1440, 1440, 12240, 21600, 83843, 174240, 496716, 1047876, 2544474, 5226636, 11469710, 22686252, 46362111, 88341788, 170960718, 314942460, 583742809, 1043489076, 1867406396, 3250795904, 5649836312, 9608059596, 16288811138]
private def C16Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -397, 0, -4764, -4764, -30966, -52404, -170170, -319188, -804369, -1502692, -3270102, -5948580, -11804471, -20745804, -38577964, -65830816, -116439208, -193620084, -329639362]
private def C17Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 540, 0, 4320, 4320, 19440, 30240, 79724, 125280, 272456, 426896, 812360, 1241808, 2212144]

private lemma polyApprox_Phi4 :
    PolyApprox 31 (fun q =>
      evalTerms phi4Terms q
        (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q)
        (evalPoly J1Poly31 q * evalPoly J5Poly31 q)) [] := by
  have hJ1 : PolyApprox 31 (fun q => evalPoly J1Poly31 q) J1Poly31 :=
    ⟨0, le_rfl, fun _ _ => by simp⟩
  have hJ5 : PolyApprox 31 (fun q => evalPoly J5Poly31 q) J5Poly31 :=
    ⟨0, le_rfl, fun _ _ => by simp⟩
  have hS1 : PolyApprox 31 (fun q => q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) S1Poly :=
    polyApprox_congr (polyApprox_add (polyApprox_shift 4 hJ1) hJ5) (b := S1Poly) (by decide)
  have hR1 : PolyApprox 31 (fun q => evalPoly J1Poly31 q * evalPoly J5Poly31 q) R1Poly :=
    polyApprox_congr (polyApprox_mul hJ1 hJ5) (b := R1Poly) (by decide)
  have hS2 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2) S2Poly := by
    have h := polyApprox_congr (polyApprox_mul hS1 hS1) (b := S2Poly) (by decide)
    convert h using 1; ext q; ring
  have hS3 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3) S3Poly := by
    have h := polyApprox_congr (polyApprox_mul hS2 hS1) (b := S3Poly) (by decide)
    convert h using 1; ext q; ring
  have hS4 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4) S4Poly := by
    have h := polyApprox_congr (polyApprox_mul hS3 hS1) (b := S4Poly) (by decide)
    convert h using 1; ext q; ring
  have hS5 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 5) S5Poly := by
    have h := polyApprox_congr (polyApprox_mul hS4 hS1) (b := S5Poly) (by decide)
    convert h using 1; ext q; ring
  have hS6 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 6) S6Poly := by
    have h := polyApprox_congr (polyApprox_mul hS5 hS1) (b := S6Poly) (by decide)
    convert h using 1; ext q; ring
  have hR2 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) R2Poly := by
    have h := polyApprox_congr (polyApprox_mul hR1 hR1) (b := R2Poly) (by decide)
    convert h using 1; ext q; ring
  have hR3 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) R3Poly := by
    have h := polyApprox_congr (polyApprox_mul hR2 hR1) (b := R3Poly) (by decide)
    convert h using 1; ext q; ring
  have hR4 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 4) R4Poly := by
    have h := polyApprox_congr (polyApprox_mul hR3 hR1) (b := R4Poly) (by decide)
    convert h using 1; ext q; ring
  have hR5 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 5) R5Poly := by
    have h := polyApprox_congr (polyApprox_mul hR4 hR1) (b := R5Poly) (by decide)
    convert h using 1; ext q; ring
  have hS0 : PolyApprox 31 (fun _ : ℂ => (1 : ℂ)) [1] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hR0 : PolyApprox 31 (fun _ : ℂ => (1 : ℂ)) [1] := hS0
  have hT1 : PolyApprox 31 (fun q => ((1 : ℤ) : ℂ) * q ^ 0 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 6 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T1Poly := by
    have h := polyApprox_congr (polyApprox_scale (1) (polyApprox_shift 0 hS6)) (b := T1Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT2 : PolyApprox 31 (fun q => ((-20 : ℤ) : ℂ) * q ^ 5 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 5 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T2Poly := by
    have h := polyApprox_congr (polyApprox_scale (-20) (polyApprox_shift 5 hS5)) (b := T2Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM3 := polyApprox_congr (polyApprox_mul hS4 hR1) (b := M3Poly) (by decide)
  have hT3 : PolyApprox 31 (fun q => ((-36 : ℤ) : ℂ) * q ^ 4 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T3Poly := by
    have h := polyApprox_congr (polyApprox_scale (-36) (polyApprox_shift 4 hM3)) (b := T3Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT4 : PolyApprox 31 (fun q => ((150 : ℤ) : ℂ) * q ^ 10 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T4Poly := by
    have h := polyApprox_congr (polyApprox_scale (150) (polyApprox_shift 10 hS4)) (b := T4Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM5 := polyApprox_congr (polyApprox_mul hS3 hR2) (b := M5Poly) (by decide)
  have hT5 : PolyApprox 31 (fun q => ((20 : ℤ) : ℂ) * q ^ 3 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T5Poly := by
    have h := polyApprox_congr (polyApprox_scale (20) (polyApprox_shift 3 hM5)) (b := T5Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM6 := polyApprox_congr (polyApprox_mul hS3 hR1) (b := M6Poly) (by decide)
  have hT6 : PolyApprox 31 (fun q => ((520 : ℤ) : ℂ) * q ^ 9 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T6Poly := by
    have h := polyApprox_congr (polyApprox_scale (520) (polyApprox_shift 9 hM6)) (b := T6Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT7 : PolyApprox 31 (fun q => ((-500 : ℤ) : ℂ) * q ^ 15 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T7Poly := by
    have h := polyApprox_congr (polyApprox_scale (-500) (polyApprox_shift 15 hS3)) (b := T7Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM8 := polyApprox_congr (polyApprox_mul hS2 hR3) (b := M8Poly) (by decide)
  have hT8 : PolyApprox 31 (fun q => ((20 : ℤ) : ℂ) * q ^ 2 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T8Poly := by
    have h := polyApprox_congr (polyApprox_scale (20) (polyApprox_shift 2 hM8)) (b := T8Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM9 := polyApprox_congr (polyApprox_mul hS2 hR2) (b := M9Poly) (by decide)
  have hT9 : PolyApprox 31 (fun q => ((924 : ℤ) : ℂ) * q ^ 8 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T9Poly := by
    have h := polyApprox_congr (polyApprox_scale (924) (polyApprox_shift 8 hM9)) (b := T9Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM10 := polyApprox_congr (polyApprox_mul hS2 hR1) (b := M10Poly) (by decide)
  have hT10 : PolyApprox 31 (fun q => ((-1880 : ℤ) : ℂ) * q ^ 14 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T10Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1880) (polyApprox_shift 14 hM10)) (b := T10Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT11 : PolyApprox 31 (fun q => ((625 : ℤ) : ℂ) * q ^ 20 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T11Poly := by
    have h := polyApprox_congr (polyApprox_scale (625) (polyApprox_shift 20 hS2)) (b := T11Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM12 := polyApprox_congr (polyApprox_mul hS1 hR3) (b := M12Poly) (by decide)
  have hT12 : PolyApprox 31 (fun q => ((520 : ℤ) : ℂ) * q ^ 7 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T12Poly := by
    have h := polyApprox_congr (polyApprox_scale (520) (polyApprox_shift 7 hM12)) (b := T12Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM13 := polyApprox_congr (polyApprox_mul hS1 hR2) (b := M13Poly) (by decide)
  have hT13 : PolyApprox 31 (fun q => ((-1380 : ℤ) : ℂ) * q ^ 13 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T13Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1380) (polyApprox_shift 13 hM13)) (b := T13Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM14 := polyApprox_congr (polyApprox_mul hS1 hR1) (b := M14Poly) (by decide)
  have hT14 : PolyApprox 31 (fun q => ((680 : ℤ) : ℂ) * q ^ 19 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T14Poly := by
    have h := polyApprox_congr (polyApprox_scale (680) (polyApprox_shift 19 hM14)) (b := T14Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT15 : PolyApprox 31 (fun q => ((-1 : ℤ) : ℂ) * q ^ 0 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 5) T15Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1) (polyApprox_shift 0 hR5)) (b := T15Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT16 : PolyApprox 31 (fun q => ((90 : ℤ) : ℂ) * q ^ 6 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 4) T16Poly := by
    have h := polyApprox_congr (polyApprox_scale (90) (polyApprox_shift 6 hR4)) (b := T16Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT17 : PolyApprox 31 (fun q => ((-397 : ℤ) : ℂ) * q ^ 12 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T17Poly := by
    have h := polyApprox_congr (polyApprox_scale (-397) (polyApprox_shift 12 hR3)) (b := T17Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT18 : PolyApprox 31 (fun q => ((540 : ℤ) : ℂ) * q ^ 18 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T18Poly := by
    have h := polyApprox_congr (polyApprox_scale (540) (polyApprox_shift 18 hR2)) (b := T18Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT19 : PolyApprox 31 (fun q => ((-196 : ℤ) : ℂ) * q ^ 24 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T19Poly := by
    have h := polyApprox_congr (polyApprox_scale (-196) (polyApprox_shift 24 hR1)) (b := T19Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hC19 : PolyApprox 31 (fun _ : ℂ => (0 : ℂ)) [] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hC18 := polyApprox_congr (polyApprox_add hT19 hC19) (b := T19Poly) (by decide)
  have hC17 := polyApprox_congr (polyApprox_add hT18 hC18) (b := C17Poly) (by decide)
  have hC16 := polyApprox_congr (polyApprox_add hT17 hC17) (b := C16Poly) (by decide)
  have hC15 := polyApprox_congr (polyApprox_add hT16 hC16) (b := C15Poly) (by decide)
  have hC14 := polyApprox_congr (polyApprox_add hT15 hC15) (b := C14Poly) (by decide)
  have hC13 := polyApprox_congr (polyApprox_add hT14 hC14) (b := C13Poly) (by decide)
  have hC12 := polyApprox_congr (polyApprox_add hT13 hC13) (b := C12Poly) (by decide)
  have hC11 := polyApprox_congr (polyApprox_add hT12 hC12) (b := C11Poly) (by decide)
  have hC10 := polyApprox_congr (polyApprox_add hT11 hC11) (b := C10Poly) (by decide)
  have hC9 := polyApprox_congr (polyApprox_add hT10 hC10) (b := C9Poly) (by decide)
  have hC8 := polyApprox_congr (polyApprox_add hT9 hC9) (b := C8Poly) (by decide)
  have hC7 := polyApprox_congr (polyApprox_add hT8 hC8) (b := C7Poly) (by decide)
  have hC6 := polyApprox_congr (polyApprox_add hT7 hC7) (b := C6Poly) (by decide)
  have hC5 := polyApprox_congr (polyApprox_add hT6 hC6) (b := C5Poly) (by decide)
  have hC4 := polyApprox_congr (polyApprox_add hT5 hC5) (b := C4Poly) (by decide)
  have hC3 := polyApprox_congr (polyApprox_add hT4 hC4) (b := C3Poly) (by decide)
  have hC2 := polyApprox_congr (polyApprox_add hT3 hC3) (b := C2Poly) (by decide)
  have hC1 := polyApprox_congr (polyApprox_add hT2 hC2) (b := C1Poly) (by decide)
  have hC0 := polyApprox_congr (polyApprox_add hT1 hC1) (b := []) (by decide)
  simpa only [phi4Terms, evalTerms] using hC0

/-! Elementary infinite product tail bound: `∏_{n ≥ 14} (1 + a_n) = 1 + O(q^14)` -/

private lemma finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hP : ‖∏ j ∈ s, (1 + a j)‖ ≤ ∏ j ∈ s, (1 + ‖a j‖) := by
      calc ‖∏ j ∈ s, (1 + a j)‖
          = ∏ j ∈ s, ‖1 + a j‖ := norm_prod _ _
        _ ≤ ∏ j ∈ s, (1 + ‖a j‖) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => by simpa using norm_add_le (1 : ℂ) (a j))
    have hrew : (1 + a i) * (∏ j ∈ s, (1 + a j)) - 1 =
        ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by ring
    rw [hrew]
    calc ‖((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))‖
        ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i * (∏ j ∈ s, (1 + a j))‖ := norm_add_le _ _
      _ = ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i‖ * ‖∏ j ∈ s, (1 + a j)‖ := by rw [norm_mul]
      _ ≤ ((∏ j ∈ s, (1 + ‖a j‖)) - 1) + ‖a i‖ * (∏ j ∈ s, (1 + ‖a j‖)) := by gcongr
      _ = (1 + ‖a i‖) * (∏ j ∈ s, (1 + ‖a j‖)) - 1 := by ring

private lemma tprod_sub_one_le_exp {a : ℕ → ℂ} (hsum : Summable (fun n => ‖a n‖)) :
    ‖(∏' n : ℕ, (1 + a n)) - 1‖ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
  have hmul : Multipliable (fun n : ℕ => 1 + a n) := multipliable_one_add_of_summable hsum
  have htend : Tendsto (fun s : Finset ℕ => ‖(∏ i ∈ s, (1 + a i)) - 1‖) atTop
      (𝓝 ‖(∏' n : ℕ, (1 + a n)) - 1‖) :=
    (hmul.hasProd.sub_const 1).norm
  refine le_of_tendsto htend (Eventually.of_forall fun s => ?_)
  calc ‖(∏ i ∈ s, (1 + a i)) - 1‖
      ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := finset_prod_sub_one_le s a
    _ ≤ (∏ i ∈ s, Real.exp ‖a i‖) - 1 := by
        gcongr with i _
        linarith [Real.add_one_le_exp ‖a i‖]
    _ = Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
        gcongr
        exact hsum.sum_le_tsum s (fun _ _ => norm_nonneg _)

private lemma prod_tail_bound {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
    let P30 := ∏ k ∈ Finset.range 30, (if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2)
    ‖P - P30‖ ≤ ‖P30‖ * (8 * ‖q‖ ^ 31) := by
  intro P P30
  have hq1 : ‖q‖ < 1 := by linarith
  let f : ℕ → ℂ := fun n => if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2
  let a : ℕ → ℂ := fun n => if 13 ∣ n + 31 then 0 else 2 * q ^ (n + 31) + q ^ (2 * (n + 31))
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 3 * ‖q‖ ^ 31 * ‖q‖ ^ n := by
    intro n
    dsimp [a]
    split_ifs
    · simp; positivity
    · calc ‖2 * q ^ (n + 31) + q ^ (2 * (n + 31))‖
          ≤ ‖2 * q ^ (n + 31)‖ + ‖q ^ (2 * (n + 31))‖ := norm_add_le _ _
        _ = 2 * ‖q‖ ^ (n + 31) + ‖q‖ ^ (2 * (n + 31)) := by simp [norm_pow]
        _ ≤ 2 * ‖q‖ ^ (n + 31) + ‖q‖ ^ (n + 31) := by
            refine add_le_add le_rfl ?_
            rw [two_mul, pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
        _ = 3 * ‖q‖ ^ 31 * ‖q‖ ^ n := by rw [pow_add]; ring
  have hgeom : Summable (fun n : ℕ => 3 * ‖q‖ ^ 31 * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq1).mul_left _
  have hsum : Summable (fun n : ℕ => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha_le hgeom
  have hP_split : P = P30 * ∏' n : ℕ, (1 + a n) := by
    let g1 : ℕ → ℂ := fun n => if n < 30 then f n else 1
    let g2 : ℕ → ℂ := fun n => if n < 30 then 1 else f n
    have hg1_supp : (Function.mulSupport g1).Finite :=
      (Finset.range 30).finite_toSet.subset (fun n hn => by
        rw [Function.mem_mulSupport] at hn
        by_contra h
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
        have : ¬ n < 30 := not_lt.mpr h
        simp [g1, this] at hn)
    have hg1_m : Multipliable g1 := multipliable_of_hasFiniteMulSupport hg1_supp
    have hg2_m : Multipliable g2 := by
      have hfn : (fun n : ℕ => (1 : ℂ) + if n < 30 then 0 else a (n - 30)) = g2 := by
        ext n; dsimp [g2, f, a]
        by_cases hlt : n < 30
        · simp [hlt]
        · have h1 : n - 30 + 31 = n + 1 := by omega
          simp only [hlt, ↓reduceIte, h1]
          split_ifs <;> ring
      rw [← hfn]
      refine multipliable_one_add_of_summable (f := fun n => if n < 30 then (0 : ℂ) else a (n - 30)) ?_
      have hsum_shift : Summable (fun n : ℕ => ‖if n < 30 then (0 : ℂ) else a (n - 30)‖) := by
        rw [← summable_nat_add_iff 30]
        refine hsum.congr fun n => ?_
        have : ¬ n + 30 < 30 := by omega
        simp [this]
      exact hsum_shift
    have hmul : (∏' n : ℕ, f n) = (∏' n : ℕ, g1 n) * (∏' n : ℕ, g2 n) := by
      rw [← hg1_m.tprod_mul hg2_m]
      congr 1; ext n; dsimp [g1, g2]; split_ifs <;> ring
    have hg1_eq : (∏' n : ℕ, g1 n) = P30 := by
      rw [tprod_eq_prod (s := Finset.range 30) (fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        simp [g1, not_lt.mpr hn])]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k < 30 := Finset.mem_range.mp hk
      simp [g1, f, hk']
    have hg2_eq : (∏' n : ℕ, g2 n) = ∏' m : ℕ, (1 + a m) := by
      let e : ℕ → ℕ := fun m => m + 30
      have hinj : Function.Injective e := fun x y hxy => by dsimp [e] at hxy; omega
      have hsupp : Function.mulSupport g2 ⊆ Set.range e := by
        intro n hn
        rw [Function.mem_mulSupport] at hn
        have hge : 30 ≤ n := by
          by_contra h; push Not at h; simp [g2, h] at hn
        exact ⟨n - 30, by dsimp [e]; omega⟩
      rw [← hinj.tprod_eq hsupp]
      congr 1; ext m
      have hm : m + 30 + 1 = m + 31 := by omega
      dsimp [e, g2, f, a]
      rw [hm]
      split_ifs <;> ring
    change (∏' n : ℕ, f n) = _
    rw [hmul, hg1_eq, hg2_eq]
  have htsum_le : ∑' n : ℕ, ‖a n‖ ≤ 4 * ‖q‖ ^ 31 := by
    calc ∑' n : ℕ, ‖a n‖
        ≤ ∑' n : ℕ, (3 * ‖q‖ ^ 31 * ‖q‖ ^ n) := hsum.tsum_le_tsum ha_le hgeom
      _ = 3 * ‖q‖ ^ 31 * (1 - ‖q‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hq1]
      _ ≤ 3 * ‖q‖ ^ 31 * (4 / 3) := by
          gcongr
          have h1 : (3 / 4 : ℝ) ≤ 1 - ‖q‖ := by linarith
          have h2 : (1 - ‖q‖)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          linarith
      _ = 4 * ‖q‖ ^ 31 := by ring
  have htsum_le1 : ∑' n : ℕ, ‖a n‖ ≤ 1 := by
    have hq31 : ‖q‖ ^ 31 ≤ 1 / 4 := by
      calc ‖q‖ ^ 31 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1.le (by decide)
        _ ≤ 1 / 4 := hq
    linarith
  have hexp_le : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 8 * ‖q‖ ^ 31 := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖a n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    have hbound : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 2 * (∑' n : ℕ, ‖a n‖) := by
      have h := Real.exp_bound' hnn (by linarith : ∑' n : ℕ, ‖a n‖ ≤ 1) (n := 1) (by decide)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h
      have hconst : (1 + 1 : ℝ) / (1 * 1) = 2 := by norm_num
      linarith
    linarith
  have hT := (tprod_sub_one_le_exp hsum).trans hexp_le
  rw [hP_split]
  have hrew : P30 * (∏' n, (1 + a n)) - P30 = P30 * ((∏' n, (1 + a n)) - 1) := by ring
  rw [hrew, norm_mul]
  gcongr

private lemma Jfun_poly_approx :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ z : ℍ, let q := cexp (2 * π * I * (z : ℂ))
        ‖q‖ ≤ r₀ → ‖q * Jfun z - evalPoly J1Poly31 q‖ ≤ K1 * ‖q‖ ^ 31 := by
  obtain ⟨CP30t, hCP30t_nn, hCP30t⟩ := evalPoly_bound P30Trunc
  obtain ⟨CP30_err, hCP30_err_nn, hP30_err⟩ := polyApprox_P30
  have hPQ_approx : PolyApprox 29 (fun q => evalPoly P30Trunc q * evalPoly Q29Poly q) [1] :=
    polyApprox_congr (polyApprox_mul ⟨0, le_rfl, fun _ _ => by simp⟩ ⟨0, le_rfl, fun _ _ => by simp⟩)
      P30_mul_Q29_check
  obtain ⟨CRinv, hCRinv_nn, hCRinv⟩ := hPQ_approx
  have hJ1_approx : PolyApprox 31
      (fun q => evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q) J1Poly31 := by
    have h1 : PolyApprox 31 (fun q => evalPoly P30Trunc q - q ^ 1 * (2 : ℂ) + q ^ 2 * evalPoly Q29Poly q)
        (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly)) := by
      refine polyApprox_add (polyApprox_sub ⟨0, le_rfl, fun _ _ => by simp⟩ ?_)
        (polyApprox_shift 2 ⟨0, le_rfl, fun _ _ => by simp⟩)
      exact polyApprox_shift 1 ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
    have h2 : PolyApprox 31 (fun q => evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q)
        (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly)) := by
      convert h1 using 1; ext q; ring
    exact polyApprox_congr h2 J1_match_check
  obtain ⟨CRJ1, hCRJ1_nn, hCRJ1⟩ := hJ1_approx
  have hsmall_exists : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      (∀ q : ℂ, ‖q‖ ≤ r₀ →
        1 / 2 ≤ ‖evalPoly P30Trunc q‖ ∧
        CP30_err * ‖q‖ ^ 31 ≤ 1 / 8 ∧
        (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) ≤ 1 / 8) := by
    have hP30_head : P30Trunc.head? = some 1 := by decide
    have hP30_0 : evalPoly P30Trunc 0 = 1 := by
      cases h : P30Trunc with
      | nil => simp [h] at hP30_head
      | cons c rest =>
        rw [h] at hP30_head
        simp only [List.head?_cons, Option.some.injEq] at hP30_head
        simp [evalPoly, hP30_head]
    have hcont : Continuous (fun q : ℂ => evalPoly P30Trunc q) := by
      have : ∀ cs : List ℤ, Continuous (fun q : ℂ => evalPoly cs q) := by
        intro cs; induction cs with
        | nil => simp [evalPoly]; fun_prop
        | cons c rest ih => simp only [evalPoly]; fun_prop
      exact this P30Trunc
    have hnhds : ∀ᶠ q in 𝓝 (0 : ℂ), 1 / 2 ≤ ‖evalPoly P30Trunc q‖ := by
      have ht : Tendsto (fun q : ℂ => ‖evalPoly P30Trunc q‖) (𝓝 0) (𝓝 1) := by
        simpa [hP30_0] using (hcont.continuousAt (x := 0)).norm.tendsto
      exact ht.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδpos, hδ⟩ := hnhds
    let D : ℝ := 8 * (CP30_err + 8 * (CP30t + CP30_err) + 1)
    let r₀ : ℝ := min (min (δ / 2) (1 / 4)) (1 / D)
    have hr₀pos : 0 < r₀ := by positivity
    refine ⟨r₀, hr₀pos, (min_le_left _ _).trans (min_le_right _ _), fun q hq => ?_⟩
    have hq1 : ‖q‖ ≤ 1 := hq.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
    have hqD : ‖q‖ ≤ 1 / D := hq.trans (min_le_right _ _)
    have hq31 : ‖q‖ ^ 31 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1 (by decide)
    refine ⟨?_, ?_, ?_⟩
    · apply hδ
      rw [dist_zero_right]
      have hle : r₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [hq, hle, hδpos]
    · calc CP30_err * ‖q‖ ^ 31 ≤ CP30_err * (1 / D) := by gcongr; exact hq31.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP30t_nn, hCP30_err_nn]
    · calc (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) ≤ (CP30t + CP30_err) * (8 * (1 / D)) := by
            gcongr; exact hq31.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP30t_nn, hCP30_err_nn]
  obtain ⟨r₀, hr₀pos, hr₀_4, hr₀_props⟩ := hsmall_exists
  let C_tail : ℝ := CP30_err + 8 * (CP30t + CP30_err)
  let K1 : ℝ := C_tail + 8 * C_tail + 2 * CRinv + CRJ1
  have hK1_nn : 0 ≤ K1 := by positivity
  refine ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, fun z => ?_⟩
  intro q hq
  have hq4 : ‖q‖ ≤ 1 / 4 := hq.trans hr₀_4
  have hq1 : ‖q‖ ≤ 1 := hq4.trans (by norm_num)
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hP30t_ge, hP30_e1, hP30_e2⟩ := hr₀_props q hq
  let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
  let P30 := ∏ k ∈ Finset.range 30, (if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2)
  have hA : Afun z = q⁻¹ * P := Afun_eq_q_prod z
  have hP30_le : ‖P30‖ ≤ CP30t + CP30_err := by
    have h1 : ‖P30‖ ≤ ‖evalPoly P30Trunc q‖ + ‖P30 - evalPoly P30Trunc q‖ := by
      simpa using norm_add_le (evalPoly P30Trunc q) (P30 - evalPoly P30Trunc q)
    have h2 := hCP30t q hq1
    have h3 := hP30_err q hq1
    have hq31 : ‖q‖ ^ 31 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
    have h4 : CP30_err * ‖q‖ ^ 31 ≤ CP30_err := mul_le_of_le_one_right hCP30_err_nn hq31
    linarith only [h1, h2, h3, h4]
  have hP_sub_P30t : ‖P - evalPoly P30Trunc q‖ ≤ C_tail * ‖q‖ ^ 31 := by
    have hrew : P - evalPoly P30Trunc q = (P - P30) + (P30 - evalPoly P30Trunc q) := by ring
    rw [hrew]
    have h1 := prod_tail_bound hq4
    have h2 := hP30_err q hq1
    calc ‖(P - P30) + (P30 - evalPoly P30Trunc q)‖
        ≤ ‖P - P30‖ + ‖P30 - evalPoly P30Trunc q‖ := norm_add_le _ _
      _ ≤ ‖P30‖ * (8 * ‖q‖ ^ 31) + CP30_err * ‖q‖ ^ 31 := by gcongr
      _ ≤ (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) + CP30_err * ‖q‖ ^ 31 := by gcongr
      _ = C_tail * ‖q‖ ^ 31 := by dsimp [C_tail]; ring
  have hP_ge : 1 / 4 ≤ ‖P‖ := by
    have h1 : ‖evalPoly P30Trunc q‖ - ‖P‖ ≤ ‖P - evalPoly P30Trunc q‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (evalPoly P30Trunc q) P
    have h2 : C_tail * ‖q‖ ^ 31 ≤ 1 / 4 := by
      have : C_tail * ‖q‖ ^ 31 = CP30_err * ‖q‖ ^ 31 + (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) := by
        dsimp [C_tail]; ring
      linarith only [this, hP30_e1, hP30_e2]
    linarith only [h1, hP30t_ge, hP_sub_P30t, h2]
  have hP_ne : P ≠ 0 := by intro h; rw [h, norm_zero] at hP_ge; linarith only [hP_ge]
  have hP30t_ne : evalPoly P30Trunc q ≠ 0 := by intro h; rw [h, norm_zero] at hP30t_ge; linarith only [hP30t_ge]
  have hP30t_inv : ‖(evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q‖ ≤ 2 * CRinv * ‖q‖ ^ 29 := by
    have hrew : (evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q =
        -(evalPoly P30Trunc q)⁻¹ * (evalPoly P30Trunc q * evalPoly Q29Poly q - 1) := by
      field_simp [hP30t_ne]; ring
    rw [hrew, norm_mul, norm_neg, norm_inv]
    have hinv2 : ‖evalPoly P30Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP30t_ge
      linarith only [h]
    have hrem : ‖evalPoly P30Trunc q * evalPoly Q29Poly q - 1‖ ≤ CRinv * ‖q‖ ^ 29 := by
      have h0 := hCRinv q hq1
      rwa [show evalPoly [1] q = 1 by simp [evalPoly]] at h0
    calc ‖evalPoly P30Trunc q‖⁻¹ * ‖evalPoly P30Trunc q * evalPoly Q29Poly q - 1‖
        ≤ 2 * (CRinv * ‖q‖ ^ 29) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 29 := by ring
  have hP_inv_diff : ‖P⁻¹ - (evalPoly P30Trunc q)⁻¹‖ ≤ 8 * C_tail * ‖q‖ ^ 31 := by
    have hrew : P⁻¹ - (evalPoly P30Trunc q)⁻¹ =
        -P⁻¹ * (evalPoly P30Trunc q)⁻¹ * (P - evalPoly P30Trunc q) := by
      field_simp [hP_ne, hP30t_ne]; ring
    rw [hrew, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv]
    have hP4 : ‖P‖⁻¹ ≤ 4 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hP_ge; linarith only [h]
    have hP2 : ‖evalPoly P30Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP30t_ge; linarith only [h]
    calc ‖P‖⁻¹ * ‖evalPoly P30Trunc q‖⁻¹ * ‖P - evalPoly P30Trunc q‖
        ≤ 4 * 2 * (C_tail * ‖q‖ ^ 31) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 31 := by ring
  have hqJ : q * Jfun z - evalPoly J1Poly31 q =
      (P - evalPoly P30Trunc q) +
      q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q) +
      (evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q) := by
    unfold Jfun
    rw [hA, mul_inv, inv_inv]
    field_simp [hq_ne]
    ring
  rw [hqJ]
  have h1 := norm_add_le
    ((P - evalPoly P30Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q))
    (evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q)
  have h2 := norm_add_le
    ((P - evalPoly P30Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹))
    (q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q))
  have h3 := norm_add_le (P - evalPoly P30Trunc q) (q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹))
  have hq2_le : ‖q ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have ht2 : ‖q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹)‖ ≤ 8 * C_tail * ‖q‖ ^ 31 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖P⁻¹ - (evalPoly P30Trunc q)⁻¹‖
        ≤ 1 * (8 * C_tail * ‖q‖ ^ 31) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 31 := one_mul _
  have ht3 : ‖q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q)‖ ≤ 2 * CRinv * ‖q‖ ^ 31 := by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ 2 * ‖(evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q‖
        ≤ ‖q‖ ^ 2 * (2 * CRinv * ‖q‖ ^ 29) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 31 := by ring
  have ht4 : ‖evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q‖ ≤
      CRJ1 * ‖q‖ ^ 31 := hCRJ1 q hq1
  have hK1_eq : K1 * ‖q‖ ^ 31 =
      C_tail * ‖q‖ ^ 31 + 8 * C_tail * ‖q‖ ^ 31 + 2 * CRinv * ‖q‖ ^ 31 + CRJ1 * ‖q‖ ^ 31 := by
    dsimp [K1]; ring
  linarith only [h1, h2, h3, hP_sub_P30t, ht2, ht3, ht4, hK1_eq]

private lemma pow_sub_pow_le {x y : ℂ} {B d : ℝ} (hB : 0 ≤ B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hxy : ‖x - y‖ ≤ d) :
    ∀ n : ℕ, ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * B ^ (n - 1) * d
  | 0 => by simp
  | 1 => by simpa using hxy
  | n + 2 => by
    have ih := pow_sub_pow_le hB hx hy hxy (n + 1)
    have hrew : x ^ (n + 2) - y ^ (n + 2) =
        (x - y) * x ^ (n + 1) + y * (x ^ (n + 1) - y ^ (n + 1)) := by ring
    rw [hrew]
    have hxn : ‖x ^ (n + 1)‖ ≤ B ^ (n + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
    have h1 : ‖(x - y) * x ^ (n + 1)‖ ≤ d * B ^ (n + 1) := by
      rw [norm_mul]; exact mul_le_mul hxy hxn (norm_nonneg _) (le_trans (norm_nonneg _) hxy)
    have h2 : ‖y * (x ^ (n + 1) - y ^ (n + 1))‖ ≤ B * (((n + 1 : ℕ) : ℝ) * B ^ n * d) := by
      rw [norm_mul]; exact mul_le_mul hy ih (norm_nonneg _) hB
    calc ‖(x - y) * x ^ (n + 1) + y * (x ^ (n + 1) - y ^ (n + 1))‖
        ≤ ‖(x - y) * x ^ (n + 1)‖ + ‖y * (x ^ (n + 1) - y ^ (n + 1))‖ := norm_add_le _ _
      _ ≤ d * B ^ (n + 1) + B * (((n + 1 : ℕ) : ℝ) * B ^ n * d) := add_le_add h1 h2
      _ = ((n + 2 : ℕ) : ℝ) * B ^ (n + 1) * d := by push_cast; ring

private lemma mono_lip {q S S₀ P P₀ : ℂ} {BS BP KS KP : ℝ}
    (hBS : 0 ≤ BS) (hBP : 0 ≤ BP) (hKS : 0 ≤ KS) (hKP : 0 ≤ KP)
    (hq1 : ‖q‖ ≤ 1)
    (hS : ‖S‖ ≤ BS) (hS₀ : ‖S₀‖ ≤ BS) (hSd : ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31)
    (hP : ‖P‖ ≤ BP) (hP₀ : ‖P₀‖ ≤ BP) (hPd : ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31)
    (c : ℂ) (k a b : ℕ) :
    ‖c * q ^ k * S ^ a * P ^ b - c * q ^ k * S₀ ^ a * P₀ ^ b‖ ≤
      ‖c‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
        BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by
  have hrew : c * q ^ k * S ^ a * P ^ b - c * q ^ k * S₀ ^ a * P₀ ^ b =
      c * q ^ k * ((S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)) := by ring
  rw [hrew, norm_mul, norm_mul, norm_pow]
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
  have hcq : ‖c‖ * ‖q‖ ^ k ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg c) hqk
  have hSa := pow_sub_pow_le hBS hS hS₀ hSd a
  have hPb := pow_sub_pow_le hBP hP hP₀ hPd b
  have hPb_le : ‖P ^ b‖ ≤ BP ^ b := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hP _
  have hS0a_le : ‖S₀ ^ a‖ ≤ BS ^ a := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hS₀ _
  have hin : ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖ ≤
      ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
        BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by
    calc ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖
        ≤ ‖(S ^ a - S₀ ^ a) * P ^ b‖ + ‖S₀ ^ a * (P ^ b - P₀ ^ b)‖ := norm_add_le _ _
      _ = ‖S ^ a - S₀ ^ a‖ * ‖P ^ b‖ + ‖S₀ ^ a‖ * ‖P ^ b - P₀ ^ b‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((a : ℝ) * BS ^ (a - 1) * (KS * ‖q‖ ^ 31)) * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * (KP * ‖q‖ ^ 31)) := by gcongr
      _ = ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
            BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by ring
  calc ‖c‖ * ‖q‖ ^ k * ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖
      ≤ ‖c‖ * (((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31) := by gcongr
    _ = ‖c‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by ring

private lemma evalTerms_lip (terms : List (ℤ × ℕ × ℕ × ℕ)) {BS BP KS KP : ℝ}
    (hBS : 0 ≤ BS) (hBP : 0 ≤ BP) (hKS : 0 ≤ KS) (hKP : 0 ≤ KP) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q S S₀ P P₀ : ℂ), ‖q‖ ≤ 1 →
      ‖S‖ ≤ BS → ‖S₀‖ ≤ BS → ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31 →
      ‖P‖ ≤ BP → ‖P₀‖ ≤ BP → ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31 →
      ‖evalTerms terms q S P - evalTerms terms q S₀ P₀‖ ≤ M * ‖q‖ ^ 31 := by
  induction terms with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp [evalTerms]⟩
  | cons t rest ih =>
    rcases t with ⟨c, k, a, b⟩
    obtain ⟨Mr, hMr_nn, hMr⟩ := ih
    let Mt : ℝ := ‖(c : ℂ)‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
      BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP))
    refine ⟨Mt + Mr, by positivity, fun q S S₀ P P₀ hq1 hS hS₀ hSd hP hP₀ hPd => ?_⟩
    simp only [evalTerms]
    have hrew : ((c : ℂ) * q ^ k * S ^ a * P ^ b + evalTerms rest q S P) -
        ((c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b + evalTerms rest q S₀ P₀) =
        ((c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b) +
        (evalTerms rest q S P - evalTerms rest q S₀ P₀) := by ring
    rw [hrew]
    have h1 := mono_lip hBS hBP hKS hKP hq1 hS hS₀ hSd hP hP₀ hPd (c : ℂ) k a b
    have h2 := hMr q S S₀ P P₀ hq1 hS hS₀ hSd hP hP₀ hPd
    calc ‖((c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b) +
            (evalTerms rest q S P - evalTerms rest q S₀ P₀)‖
        ≤ ‖(c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b‖ +
          ‖evalTerms rest q S P - evalTerms rest q S₀ P₀‖ := norm_add_le _ _
      _ ≤ Mt * ‖q‖ ^ 31 + Mr * ‖q‖ ^ 31 := add_le_add h1 h2
      _ = (Mt + Mr) * ‖q‖ ^ 31 := by ring

private lemma Ffun_isZeroAtImInfty : IsZeroAtImInfty Ffun := by
  obtain ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, hJ1_err⟩ := Jfun_poly_approx
  have hJ5_approx : PolyApprox 31 (fun q => evalPoly J1Poly31 (q ^ 5)) J5Poly31 := by
    have h1 : PolyApprox 31 (fun q => evalPoly J1Poly31 (q ^ 5)) (substPow5 J1Poly31) :=
      ⟨0, le_rfl, fun q _ => by rw [evalPoly_substPow5]; simp⟩
    exact polyApprox_congr h1 J5_match_check
  obtain ⟨CRJ5, hCRJ5_nn, hCRJ5⟩ := hJ5_approx
  obtain ⟨CRPhi, hCRPhi_nn, hCRPhi⟩ := polyApprox_Phi4
  obtain ⟨CJ1, hCJ1_nn, hCJ1⟩ := evalPoly_bound J1Poly31
  obtain ⟨CJ5, hCJ5_nn, hCJ5⟩ := evalPoly_bound J5Poly31
  let K5 : ℝ := K1 + CRJ5
  have hK5_nn : 0 ≤ K5 := by positivity
  let BS : ℝ := CJ1 + CJ5 + K1 + K5
  let BP : ℝ := (CJ1 + K1) * (CJ5 + K5)
  let KS : ℝ := K1 + K5
  let KP : ℝ := CJ1 * K5 + (CJ5 + K5) * K1
  obtain ⟨M_diff, hMdiff_nn, hLip⟩ :=
    evalTerms_lip phi4Terms (BS := BS) (BP := BP) (KS := KS) (KP := KP)
      (by positivity) (by positivity) (by positivity) (by positivity)
  let M_err : ℝ := M_diff + CRPhi
  have hMerr_nn : 0 ≤ M_err := by positivity
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  let r₁ : ℝ := min r₀ (ε / (M_err + 1))
  have hr₁_pos : 0 < r₁ := by positivity
  have htend_q : Tendsto (fun z : ℍ => cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 0) := by
    simpa [Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have hev := htend_q.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hr₁_pos)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA_bound⟩ := hev
  refine ⟨A, fun z hz => ?_⟩
  have hq_r1 : ‖cexp (2 * π * I * (z : ℂ))‖ ≤ r₁ := by
    have := hA_bound z.im hz z rfl
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  let q := cexp (2 * π * I * (z : ℂ))
  have hq_r0 : ‖q‖ ≤ r₀ := hq_r1.trans (min_le_left _ _)
  have hq1 : ‖q‖ ≤ 1 := hq_r0.trans (hr₀_4.trans (by norm_num))
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq5eq : cexp (2 * π * I * ((scaleH 5 (by decide) z : ℍ) : ℂ)) = q ^ 5 := by
    simp only [q, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq5_r0 : ‖cexp (2 * π * I * ((scaleH 5 (by decide) z : ℍ) : ℂ))‖ ≤ r₀ := by
    rw [hq5eq, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg q) hq1 (by decide)).trans hq_r0
  let u := q * Jfun z
  let v := q ^ 5 * Jfun (scaleH 5 (by decide) z)
  let u₀ := evalPoly J1Poly31 q
  let v₀ := evalPoly J5Poly31 q
  have hu_err : ‖u - u₀‖ ≤ K1 * ‖q‖ ^ 31 := hJ1_err z hq_r0
  have hv_err : ‖v - v₀‖ ≤ K5 * ‖q‖ ^ 31 := by
    have h5 := hJ1_err (scaleH 5 (by decide) z) hq5_r0
    rw [hq5eq] at h5
    have hsplit : v - v₀ = (q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)) +
        (evalPoly J1Poly31 (q ^ 5) - v₀) := by dsimp [v, v₀]; ring
    rw [hsplit]
    have hpow155 : ‖q‖ ^ 155 ≤ ‖q‖ ^ 31 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by decide)
    have h155 : K1 * ‖q ^ 5‖ ^ 31 ≤ K1 * ‖q‖ ^ 31 := by
      rw [norm_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left hpow155 hK1_nn
    have hJ5e : ‖evalPoly J1Poly31 (q ^ 5) - v₀‖ ≤ CRJ5 * ‖q‖ ^ 31 := hCRJ5 q hq1
    calc ‖(q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)) +
            (evalPoly J1Poly31 (q ^ 5) - v₀)‖
        ≤ ‖q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)‖ +
          ‖evalPoly J1Poly31 (q ^ 5) - v₀‖ := norm_add_le _ _
      _ ≤ K1 * ‖q ^ 5‖ ^ 31 + CRJ5 * ‖q‖ ^ 31 := add_le_add h5 hJ5e
      _ ≤ K1 * ‖q‖ ^ 31 + CRJ5 * ‖q‖ ^ 31 := add_le_add h155 le_rfl
      _ = K5 * ‖q‖ ^ 31 := by dsimp [K5]; ring
  have hu₀_le : ‖u₀‖ ≤ CJ1 := hCJ1 q hq1
  have hv₀_le : ‖v₀‖ ≤ CJ5 := hCJ5 q hq1
  have hu_le : ‖u‖ ≤ CJ1 + K1 := by
    have h1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by simpa using norm_add_le u₀ (u - u₀)
    have h2 : K1 * ‖q‖ ^ 31 ≤ K1 := mul_le_of_le_one_right hK1_nn (pow_le_one₀ (norm_nonneg q) hq1)
    linarith only [h1, hu₀_le, hu_err, h2]
  have hv_le : ‖v‖ ≤ CJ5 + K5 := by
    have h1 : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by simpa using norm_add_le v₀ (v - v₀)
    have h2 : K5 * ‖q‖ ^ 31 ≤ K5 := mul_le_of_le_one_right hK5_nn (pow_le_one₀ (norm_nonneg q) hq1)
    linarith only [h1, hv₀_le, hv_err, h2]
  set S := q ^ 4 * u + v
  set S₀ := q ^ 4 * u₀ + v₀
  set P := u * v
  set P₀ := u₀ * v₀
  have hq4 : ‖q ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have hS_le : ‖S‖ ≤ BS := by
    have h1 := norm_add_le (q ^ 4 * u) v
    have hqu : ‖q ^ 4 * u‖ ≤ CJ1 + K1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u) hq4).trans hu_le
    dsimp [BS]; linarith only [h1, hqu, hv_le]
  have hS₀_le : ‖S₀‖ ≤ BS := by
    have h1 := norm_add_le (q ^ 4 * u₀) v₀
    have hqu : ‖q ^ 4 * u₀‖ ≤ CJ1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u₀) hq4).trans hu₀_le
    dsimp [BS]; linarith only [h1, hqu, hv₀_le, hK1_nn, hK5_nn]
  have hS_diff : ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31 := by
    have hrew : S - S₀ = q ^ 4 * (u - u₀) + (v - v₀) := by dsimp [S, S₀]; ring
    rw [hrew]
    calc ‖q ^ 4 * (u - u₀) + (v - v₀)‖
        ≤ ‖q ^ 4 * (u - u₀)‖ + ‖v - v₀‖ := norm_add_le _ _
      _ = ‖q ^ 4‖ * ‖u - u₀‖ + ‖v - v₀‖ := by rw [norm_mul]
      _ ≤ 1 * (K1 * ‖q‖ ^ 31) + K5 * ‖q‖ ^ 31 := by gcongr
      _ = KS * ‖q‖ ^ 31 := by dsimp [KS]; ring
  have hP_le : ‖P‖ ≤ BP := by dsimp [P, BP]; rw [norm_mul]; gcongr
  have hP₀_le : ‖P₀‖ ≤ BP := by
    dsimp [P₀, BP]; rw [norm_mul]
    calc ‖u₀‖ * ‖v₀‖ ≤ CJ1 * CJ5 := by gcongr
      _ ≤ (CJ1 + K1) * (CJ5 + K5) :=
          mul_le_mul (le_add_of_nonneg_right hK1_nn) (le_add_of_nonneg_right hK5_nn) hCJ5_nn (by positivity)
  have hP_diff : ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31 := by
    have hrew : P - P₀ = u₀ * (v - v₀) + v * (u - u₀) := by dsimp [P, P₀]; ring
    rw [hrew]
    calc ‖u₀ * (v - v₀) + v * (u - u₀)‖
        ≤ ‖u₀ * (v - v₀)‖ + ‖v * (u - u₀)‖ := norm_add_le _ _
      _ = ‖u₀‖ * ‖v - v₀‖ + ‖v‖ * ‖u - u₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ CJ1 * (K5 * ‖q‖ ^ 31) + (CJ5 + K5) * (K1 * ‖q‖ ^ 31) := by gcongr
      _ = KP * ‖q‖ ^ 31 := by dsimp [KP]; ring
  have hPhi_le : ‖evalTerms phi4Terms q S₀ P₀‖ ≤ CRPhi * ‖q‖ ^ 31 := by
    have h0 := hCRPhi q hq1
    rwa [show evalPoly [] q = 0 from rfl, sub_zero] at h0
  have htot : ‖q ^ 30 * Ffun z‖ ≤ M_err * ‖q‖ ^ 31 := by
    have hq30F : q ^ 30 * Ffun z = evalTerms phi4Terms q S P := by
      simp only [Ffun, phi4Terms, evalTerms]
      dsimp [S, P, u, v]
      push_cast
      ring
    rw [hq30F]
    have hrew : evalTerms phi4Terms q S P =
        (evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀) +
        evalTerms phi4Terms q S₀ P₀ := by ring
    rw [hrew]
    have hd := hLip q S S₀ P P₀ hq1 hS_le hS₀_le hS_diff hP_le hP₀_le hP_diff
    calc ‖(evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀) +
            evalTerms phi4Terms q S₀ P₀‖
        ≤ ‖evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀‖ +
          ‖evalTerms phi4Terms q S₀ P₀‖ := norm_add_le _ _
      _ ≤ M_diff * ‖q‖ ^ 31 + CRPhi * ‖q‖ ^ 31 := add_le_add hd hPhi_le
      _ = M_err * ‖q‖ ^ 31 := by dsimp [M_err]; ring
  rw [norm_mul, norm_pow] at htot
  have hqpos : 0 < ‖q‖ ^ 30 := pow_pos (norm_pos_iff.mpr hq_ne) 30
  have hF_le : ‖Ffun z‖ ≤ M_err * ‖q‖ := by
    have h1 : ‖q‖ ^ 30 * ‖Ffun z‖ ≤ ‖q‖ ^ 30 * (M_err * ‖q‖) := by
      calc ‖q‖ ^ 30 * ‖Ffun z‖ ≤ M_err * ‖q‖ ^ 31 := htot
        _ = ‖q‖ ^ 30 * (M_err * ‖q‖) := by ring
    exact le_of_mul_le_mul_left h1 hqpos
  calc ‖Ffun z‖ ≤ M_err * ‖q‖ := hF_le
    _ ≤ M_err * (ε / (M_err + 1)) := by gcongr; exact hq_r1.trans (min_le_right _ _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith only [hε]

/-! ### Section 6: Modular form of weight 0, constancy, vanishing, and final proof of `H4` -/

private def F_modForm : ModularForm (Gamma0 130) 0 where
  toFun := Ffun
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    ext z
    change (Ffun ∣[(0 : ℤ)] γ) z = Ffun z
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact Ffun_Gamma0_130_invariant hγ z
  holo' := mdifferentiable_Ffun
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    obtain ⟨γ₀, W, U, hγ₀, hW, hUdet, hU10, hdecomp⟩ := exists_cusp_decomp_130 g
    have hFU_bdd : IsBoundedAtImInfty (Ffun ∣[(0 : ℤ)] U) :=
      Ffun_isZeroAtImInfty.isBoundedAtImInfty.slash 0 hU10
    have heq : (Ffun ∣[(0 : ℤ)] g) = (U.det.val : ℂ) • (Ffun ∣[(0 : ℤ)] U) := by
      ext τ
      rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
        ModularForm.slash_apply]
      have hdet_abs : |(U.det.val : ℝ)| = U.det.val := abs_of_pos hUdet
      have hσ : UpperHalfPlane.σ U (Ffun (U • τ)) = Ffun (U • τ) := by
        simp only [UpperHalfPlane.σ, hUdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
      rw [hσ, hdet_abs, zero_sub, zpow_neg_one, neg_zero, zpow_zero, mul_one]
      have hsmul : g • τ = γ₀ • (W • (U • τ)) := by
        change (mapGL ℝ g) • τ = (mapGL ℝ γ₀) • (W • (U • τ))
        rw [hdecomp, mul_smul, mul_smul]
      rw [hsmul, Ffun_Gamma0_130_invariant hγ₀, hW]
      have hUne : (U.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUdet.ne'
      field_simp [hUne]
    rw [heq]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hFU_bdd ⊢
    obtain ⟨M, A, hMA⟩ := hFU_bdd
    refine ⟨‖(U.det.val : ℂ)‖ * max M 0, A, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMA z hz).trans (le_max_left M 0)) (norm_nonneg _)

private lemma Ffun_eq_zero (z : ℍ) : Ffun z = 0 := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F_modForm
  have hF_const : ∀ w : ℍ, Ffun w = c := fun w => congr_fun hc w
  have hc0 : c = 0 := by
    have ht1 : Tendsto Ffun atImInfty (𝓝 0) := Ffun_isZeroAtImInfty
    have ht2 : Tendsto Ffun atImInfty (𝓝 c) := by
      have : Ffun = Function.const ℍ c := funext hF_const
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht2 ht1
  rw [hF_const z, hc0]

private theorem target_proof : OMAR1.H4 := by
  intro t
  let y : ℝ := Real.sqrt (5 / 26) * Real.exp t
  let yn : ℝ := Real.sqrt (5 / 26) * Real.exp (-t)
  have hy_pos : 0 < y := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos t)
  have hyn_pos : 0 < yn := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos (-t))
  let y5 : ℝ := y / 5
  have hy5_pos : 0 < y5 := div_pos hy_pos (by norm_num)
  let z : ℍ := ⟨I * (y5 : ℂ), by simpa [Complex.mul_im] using hy5_pos⟩
  have hz5 : scaleH 5 (by decide) z = ⟨I * (y : ℂ), by simpa [Complex.mul_im] using hy_pos⟩ := by
    ext
    simp only [coe_scaleH, z, y5, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hW26_z : W26 • z = ⟨I * (yn : ℂ), by simpa [Complex.mul_im] using hyn_pos⟩ := by
    ext
    rw [W26, coe_mkGLPos_smul]
    simp only [z, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, zero_mul, zero_add, add_zero]
    have hprod : 26 * y5 * yn = 1 := by
      dsimp [y5, y, yn]
      have hsq : Real.sqrt (5 / 26) * Real.sqrt (5 / 26) = 5 / 26 :=
        Real.mul_self_sqrt (by norm_num)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 26 * (Real.sqrt (5 / 26) * Real.exp t / 5) * (Real.sqrt (5 / 26) * Real.exp (-t))
          = (26 / 5) * (Real.sqrt (5 / 26) * Real.sqrt (5 / 26)) * (Real.exp t * Real.exp (-t)) := by
            ring
        _ = (26 / 5) * (5 / 26) * 1 := by rw [hsq, hexp]
        _ = 1 := by norm_num
    have hprodC : (26 : ℂ) * (y5 : ℂ) * (yn : ℂ) = 1 := by
      have := congr_arg ((↑) : ℝ → ℂ) hprod
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] using this
    have hden : (26 : ℂ) * (I * (y5 : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy5_pos.ne'))
    rw [div_eq_iff hden]
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -((26 : ℂ) * (y5 : ℂ) * (yn : ℂ)) * hI2 + hprodC
  have hJ_pos : Jfun (scaleH 5 (by decide) z) = (realJ y : ℂ) := by
    rw [hz5]; exact Jfun_I_mul_real hy_pos
  have hJ_neg : Jfun z = (realJ yn : ℂ) := by
    rw [← Jfun_W26 z, hW26_z]; exact Jfun_I_mul_real hyn_pos
  have hF0 := Ffun_eq_zero z
  unfold Ffun at hF0
  rw [hJ_pos, hJ_neg] at hF0
  let s : ℝ := realJ y + realJ yn
  let p : ℝ := realJ y * realJ yn
  have hcast :
      ((s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
        - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
        + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
        + 540 * p ^ 2 - 196 * p : ℝ) : ℂ) = 0 := by
    dsimp only [s, p]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination hF0
  have hreal :
      s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
        - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
        + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
        + 540 * p ^ 2 - 196 * p = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  exact hreal

end

end Mo492147R1H4Proof

theorem OMAR1.h4_proof : OMAR1.H4 :=
  Mo492147R1H4Proof.target_proof


end

theorem OMA.solution : type_of% @OMA.S_mo_492147.main :=
  OMAR1.main Mo492147R1H1Proof.target_proof OMAR1.h2_proof
    Mo492147R1H3Proof.target_proof OMAR1.h4_proof
