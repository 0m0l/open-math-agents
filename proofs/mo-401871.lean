import OMAStatements.S_mo_401871
import Mathlib
-- Credit: @evstki

open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open OMA.S_mo_401871

noncomputable section
namespace OMA.P_mo_401871

private def Entire (a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Summable fun k => |a k| * r ^ k

private def D (a : ℕ → ℝ) (k : ℕ) := (k : ℝ) * a k

private def P (a : ℕ → ℝ) (z : ℂ) := ∑' k, (a k : ℂ) * z ^ k

private def p (a : ℕ → ℝ) (x : ℝ) := ∑' k, a k * x ^ k

private lemma Entire.d {a} (h : Entire a) : Entire (D a) := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (h (2*r) (by positivity))
  rw [D, abs_mul, Nat.abs_cast, mul_pow]
  have hi : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  calc
    _ ≤ 2 ^ i * |a i| * r ^ i := by gcongr
    _ = _ := by ring

private lemma Entire.cs {a} (h : Entire a) (z : ℂ) :
    Summable fun k => (a k : ℂ) * z ^ k := by
  apply Summable.of_norm_bounded (h ‖z‖ (norm_nonneg _))
  simp [norm_pow]

private lemma Entire.rs {a} (h : Entire a) (x : ℝ) :
    Summable fun k => a k * x ^ k := by
  apply Summable.of_norm_bounded (h |x| (abs_nonneg _))
  simp

private lemma preal (a : ℕ → ℝ) (x : ℝ) : P a x = (p a x : ℂ) := by
  simp [P, p, Complex.ofReal_tsum]

private lemma Entire.diff {a} (h : Entire a) (z : ℂ) :
    HasDerivAt (P a) (∑' k, (D a k : ℂ) * z ^ (k - 1)) z := by
  let R := ‖z‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k w => (a k : ℂ) * w ^ k)
    (g' := fun k w => (D a k : ℂ) * w ^ (k - 1)) (h.d R (by linarith)) Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected ?_ ?_ hz (h.cs z) hz
  · intro k w _
    refine ((hasDerivAt_pow k w).const_mul _).congr_deriv ?_
    simp only [D, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · intro k w hw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hw' : ‖w‖ ≤ R := by simpa using (Metric.mem_ball.mp hw).le
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hw' _).trans
      (pow_le_pow_right₀ hR (Nat.sub_le _ _))) (abs_nonneg _)

private lemma Entire.der {a} (h : Entire a) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (P a) (P (D a) z / z) z := by
  refine (h.diff z).congr_deriv ?_
  rw [P, ← tsum_div_const]
  apply tsum_congr
  rintro (_ | k)
  · simp [D]
  · simp [pow_succ, ← mul_assoc, hz]

private lemma Entire.cont {a} (h : Entire a) : Continuous (p a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  simpa only [preal, Complex.ofReal_re] using (h.diff (x : ℂ)).real_of_complex.continuousAt

private def A (s : ℝ) (k : ℕ) := s ^ k / (k.factorial : ℝ) ^ 2
private def B (s : ℝ) (k : ℕ) := (harmonic k : ℝ) * A s k

private lemma ea (s : ℝ) : Entire (A s) := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (Real.summable_pow_div_factorial (|s| * r))
  rw [A, abs_div, abs_pow, abs_of_nonneg (sq_nonneg (i.factorial : ℝ)), div_mul_eq_mul_div, mul_pow]
  have hi : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma eb (s : ℝ) : Entire (B s) := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((ea s).d r hr)
  have hi : |(harmonic i : ℝ)| ≤ i := by
    induction i with
    | zero => simp [harmonic_zero]
    | succ i ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add ih (by
        rw [abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (by simp)))
  rw [B, D, abs_mul, abs_mul, Nat.abs_cast]
  gcongr

private lemma recA (s : ℝ) (k : ℕ) :
    D (D (A s)) (k+1) = s * A s k := by
  simp only [D, A, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private lemma recB (s : ℝ) (k : ℕ) :
    D (D (B s)) (k+1) = s * B s k + D (A s) (k+1) := by
  rw [show s * B s k = (harmonic k : ℝ) * D (D (A s)) (k+1) by rw [recA, B]; ring]
  simp only [D, B, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  field_simp
  ring

private lemma shA (s : ℝ) (z : ℂ) :
    P (D (D (A s))) z = s * z * P (A s) z := by
  rw [P, P, ((ea s).d.d.cs z).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [show D (D (A s)) 0 = 0 by simp [D], Complex.ofReal_zero, zero_mul, zero_add]
  apply tsum_congr
  intro k
  rw [recA, Complex.ofReal_mul, pow_succ]
  ring

private lemma shB (s : ℝ) (z : ℂ) :
    P (D (D (B s))) z = s * z * P (B s) z + P (D (A s)) z := by
  unfold P
  rw [← sub_eq_iff_eq_add, ← ((eb s).d.d.cs z).tsum_sub ((ea s).d.cs z),
    (((eb s).d.d.cs z).sub ((ea s).d.cs z)).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [show D (D (B s)) 0 = 0 by simp [D], show D (A s) 0 = 0 by simp [D],
    Complex.ofReal_zero, zero_mul, sub_zero, zero_add]
  apply tsum_congr
  intro k
  rw [recB, Complex.ofReal_add, Complex.ofReal_mul, pow_succ]
  ring


private def L (z : ℂ) := Complex.log z / 2 + eulerMascheroniConstant
private def U (s : ℝ) (z : ℂ) := P (B s) z - L z * P (A s) z
private def V (s : ℝ) (z : ℂ) :=
  P (D (B s)) z - L z * P (D (A s)) z - P (A s) z / 2

private lemma systemC (s : ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (U s) (V s z / z) z ∧ HasDerivAt (V s) (s * U s z) z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hl : HasDerivAt L (z⁻¹ / 2) z :=
    ((Complex.hasDerivAt_log (Or.inl hz)).div_const _).add_const _
  constructor
  · refine (((eb s).der hn).sub (hl.mul ((ea s).der hn))).congr_deriv ?_
    unfold V
    ring
  · refine ((((eb s).d.der hn).sub (hl.mul ((ea s).d.der hn))).sub
      (((ea s).der hn).div_const 2)).congr_deriv ?_
    rw [shA, shB, U]
    field_simp
    ring

private def l (x : ℝ) := log x / 2 + eulerMascheroniConstant
private def u (s x : ℝ) := p (B s) x - l x * p (A s) x
private def v (s x : ℝ) := p (D (B s)) x - l x * p (D (A s)) x - p (A s) x / 2

private lemma ur (s : ℝ) {x : ℝ} (hx : 0 < x) : U s x = (u s x : ℂ) := by
  simp [U, L, u, l, preal, Complex.ofReal_log hx.le]

private lemma vr (s : ℝ) {x : ℝ} (hx : 0 < x) : V s x = (v s x : ℂ) := by
  simp [V, L, v, l, preal, Complex.ofReal_log hx.le]

private lemma system (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u s) (v s x / x) x ∧ HasDerivAt (v s) (s * u s x) x := by
  obtain ⟨hu, hv⟩ := systemC s (z := x) hx
  rw [vr s hx, ← Complex.ofReal_div] at hu
  rw [ur s hx, ← Complex.ofReal_mul] at hv
  constructor
  · refine hu.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using by simp [ur s hy]
  · refine hv.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using by simp [vr s hy]

private lemma sumU (s x : ℝ) :
    HasSum (fun k => ((harmonic k : ℝ) - l x) * A s k * x ^ k) (u s x) := by
  refine (((eb s).rs x).hasSum.sub (((ea s).rs x).hasSum.mul_left (l x))).congr_fun ?_
  intro k
  simp only [B]
  ring

private lemma input {x : ℝ} (hx : 0 < x) :
    besselInput x = 4 / π * (u 1 (4*x) + u (-1) (4*x)) := by
  unfold besselInput
  congr 1
  refine HasSum.tsum_eq (((sumU 1 (4*x)).add (sumU (-1) (4*x))).congr_fun ?_)
  intro k
  have hl : l (4*x) = log (2 * √x) + eulerMascheroniConstant := by
    rw [l, log_mul (by norm_num) hx.ne', log_mul (by norm_num) (by positivity), log_sqrt hx.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  simp only [hl, A, one_pow]
  ring

-- Compare the logarithmic series with its positive companion. The second
-- moment of the weights at t² is exactly t² times their total mass.
private lemma hBounds (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    let a := (harmonic k : ℝ) - l (t^2)
    a ≤ ((1 + 1/t) * k^2 / t^2 + (2/t - 1)) / 2 ∧
    ((1 - 1/t) - (1 + 1/t) * (t^2 / ((k : ℝ)+1)^2)) / 2 ≤ a := by
  have ht0 : 0 < t := by linarith
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hu := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have hd := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k+1)
  simp only [eulerMascheroniSeq] at hu
  simp only [eulerMascheroniSeq', Nat.succ_ne_zero, ↓reduceIte, harmonic_succ, Rat.cast_add,
    Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one] at hd
  have h₁ := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1)^2 / t^2 by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < t^2 / ((k : ℝ) + 1)^2 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h₁ h₂
  dsimp only [l]
  rw [log_pow]
  push_cast at *
  constructor
  · have hh : ((k : ℝ) + 1)^2 / t^2 ≤ (1 + 1/t) * k^2 / t^2 + 2/t := by
      field_simp
      nlinarith [sq_nonneg ((k : ℝ) - t)]
    linarith
  · have hh : 2 * ((k : ℝ) + 1)⁻¹ ≤ 1/t + 1/t * (t^2 / ((k : ℝ)+1)^2) := by
      field_simp
      nlinarith [sq_nonneg ((k : ℝ) + 1 - t)]
    linarith

private def i0 := p (A 1)
private def i1 := p (D (A 1))

private lemma iPos {x : ℝ} (hx : 0 < x) : 0 < i0 x := by
  unfold i0 p
  rw [((ea 1).rs x).tsum_eq_zero_add]
  exact add_pos_of_pos_of_nonneg (by simp [A]) (tsum_nonneg fun k => by unfold A; positivity)

private lemma moment {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (k : ℝ)^2 / x * (A 1 k * x^k)) (i0 x) := by
  have h : p (D (D (A 1))) x = x * i0 x := by
    have e := shA 1 x
    simp only [preal, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at e
    exact e
  have H := (((ea 1).d.d.rs x).hasSum).div_const x
  change HasSum _ (p (D (D (A 1))) x / x) at H
  rw [h, mul_div_cancel_left₀ _ hx.ne'] at H
  refine H.congr_fun fun k => ?_
  unfold D
  ring

private lemma ratioBound {t : ℝ} (ht : 1 ≤ t) :
    |u 1 (t^2) / i0 (t^2)| ≤ 2/t := by
  have ht0 : 0 < t := by linarith
  have hx : 0 < t ^ 2 := by positivity
  have hi := iPos hx
  have h : HasSum (fun k => A 1 k * (t^2)^k) (i0 (t^2)) := ((ea 1).rs _).hasSum
  have h' : HasSum (fun k : ℕ => t^2 / ((k : ℝ)+1)^2 * (A 1 k * (t^2)^k))
      (i0 (t^2) - 1) := by
    have H := (hasSum_nat_add_iff (f := fun k => A 1 k * (t^2)^k) (g := i0 (t^2)-1) 1).mpr
      (by simpa [A] using h)
    refine H.congr_fun fun k => ?_
    simp only [A, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  rw [abs_div, abs_of_pos hi, div_le_iff₀ hi, abs_le]
  have hw (k : ℕ) : 0 ≤ A 1 k * (t^2)^k := by unfold A; positivity
  constructor
  · have H := hasSum_le (fun k => by
      convert mul_le_mul_of_nonneg_right (hBounds k ht).2 (hw k) using 1 <;> ring)
      (((h.mul_left (1 - 1/t)).sub (h'.mul_left (1 + 1/t))).div_const 2) (sumU 1 (t^2))
    field_simp at H ⊢
    linarith
  · have H := hasSum_le (fun k => by
      convert mul_le_mul_of_nonneg_right (hBounds k ht).1 (hw k) using 1 <;> ring)
      (sumU 1 (t^2)) ((((moment hx).mul_left (1 + 1/t)).add (h.mul_left (2/t - 1))).div_const 2)
    field_simp at H ⊢
    linarith

private lemma iSystem {x : ℝ} (hx : 0 < x) :
    HasDerivAt i0 (i1 x / x) x ∧ HasDerivAt i1 (i0 x) x := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ha := ((ea 1).der hn)
  have hb := ((ea 1).d.der hn)
  rw [shA, Complex.ofReal_one, one_mul, mul_div_cancel_left₀ _ hn] at hb
  rw [preal, ← Complex.ofReal_div] at ha
  constructor
  · simpa only [i0, i1, preal, Complex.ofReal_re] using ha.real_of_complex
  · simpa only [i0, i1, preal, Complex.ofReal_re] using hb.real_of_complex

private lemma decreasing {f g : ℝ → ℝ} (d : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (h : ∀ x, 0 < x → g x ≤ 0) : AntitoneOn f (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))

private lemma kSign {x : ℝ} (hx : 0 < x) : u 1 x * v 1 x ≤ 0 := by
  let c (t : ℝ) := u 1 (t^2) / i0 (t^2)
  have hc : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using ratioBound ht
  have H := (tendsto_const_nhds (x := u 1 x) |>.sub (hc.mul_const (i0 x))).mul
    (tendsto_const_nhds (x := v 1 x) |>.sub (hc.mul_const (i1 x)))
  simp only [zero_mul, sub_zero] at H
  refine le_of_tendsto H ?_
  filter_upwards [eventually_ge_atTop (max 1 x)] with t ht
  obtain ⟨ht1, htx⟩ := max_le_iff.mp ht
  have ht2 : x ≤ t^2 := by nlinarith
  let f y := u 1 y - c t * i0 y
  let g y := v 1 y - c t * i1 y
  have hfg : AntitoneOn (fun y => -(f y * g y)) (Ioi 0) := by
    apply decreasing (g := fun y => -(g y / y * g y + f y * f y))
    · intro y hy
      obtain ⟨a,b⟩ := system 1 hy
      obtain ⟨d,e⟩ := iSystem hy
      have df : HasDerivAt f (g y / y) y := by
        refine (a.sub (d.const_mul (c t))).congr_deriv ?_
        unfold g
        ring
      rw [one_mul] at b
      exact (df.mul (b.sub (e.const_mul (c t)))).neg
    · intro y hy
      rw [neg_nonpos, div_mul_eq_mul_div]
      exact add_nonneg (div_nonneg (mul_self_nonneg _) hy.le) (mul_self_nonneg _)
  have he : f (t^2) = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (iPos (hx.trans_le ht2)).ne').symm
  have hh := hfg hx (hx.trans_le ht2) ht2
  dsimp only at hh
  rw [he, zero_mul] at hh
  exact neg_le_neg_iff.mp hh


private def W (x : ℝ) := 1 + |log x|

private lemma w1 (x : ℝ) : 1 ≤ W x := le_add_of_nonneg_right (abs_nonneg _)
private lemma wp (x : ℝ) : 0 < W x := zero_lt_one.trans_le (w1 x)

private lemma wmul {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : W (a*x) ≤ W a * W x := by
  unfold W
  rw [log_mul ha.ne' hx.ne']
  nlinarith [abs_add_le (log a) (log x), mul_nonneg (abs_nonneg (log a)) (abs_nonneg (log x))]

private lemma energy {s : ℝ} (hs : |s| = 1) :
    AntitoneOn (fun x => u s x ^ 2 + v s x ^ 2 / x) (Ioi 0) := by
  apply decreasing (g := fun x => 2 * (1+s) * (u s x * v s x) / x - v s x ^ 2 / x^2)
  · intro x hx
    obtain ⟨du,dv⟩ := system s hx
    refine ((du.pow 2).add ((dv.pow 2).div (hasDerivAt_id' x) hx.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  · intro x hx
    refine sub_nonpos.mpr (le_trans ?_ (show 0 ≤ v s x ^ 2 / x^2 by positivity))
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (kSign hx)) hx.le
    · norm_num

private lemma smallBound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |u s x| + |v s x| ≤ C * W x := by
  let f x := |p (B s) x| + |p (D (B s)) x| +
    (1 + |eulerMascheroniConstant|) * (|p (A s) x| + |p (D (A s)) x|) + |p (A s) x| / 2
  have cf : Continuous f :=
    (((eb s).cont.abs.add (eb s).d.cont.abs).add (continuous_const.mul
      ((ea s).cont.abs.add (ea s).d.cont.abs))).add ((ea s).cont.abs.div_const _)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    cf.continuousOn
  refine ⟨|C|+1, by positivity, fun x hx => ?_⟩
  have hf : f x ≤ |C| + 1 := (le_abs_self _).trans ((hC x hx).trans
    ((le_abs_self C).trans (by linarith)))
  have hl : |l x| ≤ (1 + |eulerMascheroniConstant|) * W x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold W
    nlinarith [abs_nonneg (log x), mul_nonneg (abs_nonneg eulerMascheroniConstant)
      (abs_nonneg (log x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (wp x).le)
  unfold u v
  refine (add_le_add (abs_sub _ _) ((abs_sub _ _).trans
    (add_le_add_left (abs_sub _ _) _))).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold f
  have H (a : ℝ) := mul_le_mul_of_nonneg_right hl (abs_nonneg a)
  have G (a : ℝ) := mul_le_mul_of_nonneg_left (w1 x) (abs_nonneg a)
  linarith only [H (p (A s) x), H (p (D (A s)) x), G (p (B s) x),
    G (p (D (B s)) x), G (p (A s) x)]

private lemma bounds {s : ℝ} (hs : |s| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      |u s x| ≤ C * W x ∧ |v s x| ≤ (1 + √x) * (C * W x) ∧ (1 ≤ x → |u s x| ≤ C) := by
  obtain ⟨B,hB,h⟩ := smallBound s
  refine ⟨B, hB, fun x hx => ?_⟩
  have hw := le_mul_of_one_le_right hB.le (w1 x)
  rcases lt_or_ge x 1 with hlt | hge
  · have H := h x ⟨hx.le, hlt.le⟩
    refine ⟨by linarith [abs_nonneg (v s x)], ?_, fun H' => (hlt.not_ge H').elim⟩
    exact (show |v s x| ≤ B * W x by linarith [abs_nonneg (u s x)]).trans
      (le_mul_of_one_le_left (mul_nonneg hB.le (wp x).le) (by simp))
  have H := energy hs (show (1 : ℝ) ∈ Ioi 0 by norm_num) hx hge
  have H1 := h 1 ⟨by norm_num, le_rfl⟩
  simp [W] at H1
  simp only [div_one] at H
  have H2 : u s x ^ 2 + v s x ^ 2 / x ≤ B^2 := by
    refine H.trans ?_
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ |u s 1| + |v s 1|) hB.le |>.mpr H1,
      sq_abs (u s 1), sq_abs (v s 1), mul_nonneg (abs_nonneg (u s 1)) (abs_nonneg (v s 1))]
  have hu : |u s x| ≤ B := by
    nlinarith [sq_abs (u s x), show 0 ≤ v s x ^ 2 / x by positivity]
  refine ⟨hu.trans hw, ?_, fun _ => hu⟩
  have hv : v s x ^ 2 ≤ B^2 * x := (div_le_iff₀ hx).mp (by linarith [sq_nonneg (u s x)])
  calc
    |v s x| ≤ √x * B := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, sq_sqrt hx.le, mul_comm]
      exact hv
    _ ≤ _ := by gcongr; linarith


-- Along a short complex line segment, scale the second component by
-- 1 + √x so the growth rate is linear in √x.
private def vec (s x : ℝ) (z : ℂ) : ℂ × ℂ :=
  (U s (z*x), V s (z*x) / (↑(1 + √x : ℝ) : ℂ))

private lemma vecNorm (s : ℝ) {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖vec s x z‖ = max ‖U s (z*x)‖ (‖V s (z*x)‖ / (1 + √x)) := by
  simp only [vec, Prod.norm_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 + √x by positivity)]

private lemma scaledC (s : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => U s (w*x)) (V s (z*x) / z) z ∧
    HasDerivAt (fun w : ℂ => V s (w*x)) ((s : ℂ) * U s (z*x) * x) z := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨hu,hv⟩ := systemC s (z := z*x) (by simpa using mul_pos hz hx)
  have h := (hasDerivAt_id' z).mul_const (x : ℂ)
  rw [one_mul] at h
  have hu' := HasDerivAt.comp (h := fun w : ℂ => w*x) z hu h
  have hv' := HasDerivAt.comp (h := fun w : ℂ => w*x) z hv h
  exact ⟨hu'.congr_deriv (by field_simp), hv'⟩

private lemma vecGrowth {s a b x : ℝ} (hs : |s| = 1) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) {z : ℂ} (hz : a / 2 ≤ z.re) {d : ℂ} (hd : ‖d‖ ≤ b)
    (hd' : ‖d‖ ≤ b * (a / 2)) :
    ∃ w : ℂ × ℂ, HasDerivAt (vec s x) w z ∧
      ‖d • w‖ ≤ b * (1 + √x) * ‖vec s x z‖ := by
  obtain ⟨du,dv⟩ := scaledC s hx (show 0 < z.re by linarith)
  refine ⟨_, du.prodMk (dv.div_const (↑(1 + √x : ℝ) : ℂ)), ?_⟩
  have hz' := hz.trans (Complex.re_le_norm z)
  have hz0 : 0 < ‖z‖ := by linarith
  have hq : 0 < 1 + √x := by positivity
  have h1 : ‖U s (z*x)‖ ≤ ‖vec s x z‖ := by rw [vecNorm s hx]; exact le_max_left _ _
  have h2 : ‖V s (z*x)‖ ≤ ‖vec s x z‖ * (1 + √x) := by
    rw [← div_le_iff₀ hq, vecNorm s hx]; exact le_max_right _ _
  rw [norm_smul, Prod.norm_def, mul_max_of_nonneg _ _ (norm_nonneg _)]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul,
    abs_of_pos hx, abs_of_pos hq]
  apply max_le
  · rw [← mul_div_assoc, div_le_iff₀ hz0]
    calc
      _ ≤ b * ‖z‖ * (‖vec s x z‖ * (1 + √x)) := by
        exact mul_le_mul (hd'.trans (by gcongr)) h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [← mul_div_assoc, div_le_iff₀ hq]
    have hxx : x ≤ (1 + √x)^2 := by nlinarith [sq_sqrt hx.le, sqrt_nonneg x]
    calc
      _ ≤ b * (‖vec s x z‖ * (1 + √x)^2) := by gcongr
      _ = _ := by ring

private lemma segment {s a b x : ℝ} (hs : |s| = 1) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) {z : ℂ} (hz : z ∈ Metric.ball (a : ℂ) (min (a/2) (min b (b*(a/2))))) :
    ‖vec s x z‖ ≤ ‖vec s x a‖ * exp (b * (1 + √x)) := by
  let d := z - (a : ℂ)
  let r (t : ℝ) := (a : ℂ) + t * d
  let f (t : ℝ) := vec s x (r t)
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at hz
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ w, HasDerivAt f w t ∧ ‖w‖ ≤ b * (1 + √x) * ‖f t‖ + 0 := by
    have hr : a/2 ≤ (r t).re := by
      have hh : ‖(t : ℂ)*d‖ ≤ a/2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz.1.le
      simp only [r, Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm ((t : ℂ)*d)).trans hh)).1]
    obtain ⟨w, dw, hw⟩ := vecGrowth hs ha hb hx hr (d := d) hz.2.1.le hz.2.2.le
    have dr : HasDerivAt r d t := by
      simpa only [one_mul] using (((hasDerivAt_id' (t : ℂ)).mul_const d).const_add
        (a : ℂ)).comp_ofReal
    exact ⟨_, dw.scomp t dr, by simpa only [add_zero] using hw⟩
  choose! w dw hw using h
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := w)
    (a := 0) (b := 1) (fun t ht => (dw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dw t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (le_refl _)
    (fun t ht => hw t (Ico_subset_Icc_self ht)) 1 (by simp)
  simpa [f, r, d, gronwallBound_ε0] using H


private lemma vecBase {s : ℝ} (hs : |s| = 1) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖vec s x a‖ ≤ C * W x := by
  obtain ⟨C,hC,H⟩ := bounds hs
  have hw := wp a
  refine ⟨(1 + √a) * C * W a, by positivity, fun x hx => ?_⟩
  have hxw := wp x
  rw [vecNorm s hx, ← Complex.ofReal_mul, ur s (mul_pos ha hx), vr s (mul_pos ha hx),
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨hu,hv,_⟩ := H (a*x) (mul_pos ha hx)
  apply max_le
  · calc
      _ ≤ C * (W a * W x) := hu.trans (by gcongr; exact wmul ha hx)
      _ ≤ (1 + √a) * (C * (W a * W x)) := le_mul_of_one_le_left (by positivity) (by simp)
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity : 0 < 1 + √x)]
    rw [sqrt_mul ha.le] at hv
    have Hax : 1 + √a * √x ≤ (1 + √a) * (1 + √x) := by
      nlinarith [sqrt_nonneg a, sqrt_nonneg x]
    calc
      _ ≤ (1 + √a) * (1 + √x) * (C * (W a * W x)) :=
        hv.trans (mul_le_mul Hax (mul_le_mul_of_nonneg_left (wmul ha hx) hC.le)
          (mul_nonneg hC.le (wp _).le) (by positivity))
      _ = _ := by ring

private def momentWeight (η x : ℝ) := W x ^ 2 * exp (η * √x)

private lemma localBound {s a η : ℝ} (hs : |s| = 1) (ha : 0 < a) (he : 0 < η) :
    ∃ S : Set ℂ, IsOpen S ∧ (a : ℂ) ∈ S ∧ ∃ C : ℝ, ∀ z ∈ S, 0 < z.re ∧
      ∀ x : ℝ, 0 < x → ‖U s (z*x)‖ ≤ C * momentWeight η x ∧
        ‖V s (z*x) / z‖ ≤ C * momentWeight η x := by
  let b := η/2
  have hb : 0 < b := half_pos he
  obtain ⟨C,hC,H⟩ := vecBase hs ha
  let K := (1 + 1/b) * C * exp b
  refine ⟨Metric.ball (a : ℂ) (min (a/2) (min b (b*(a/2)))), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), (1 + 2/a)*K, fun z hz => ?_⟩
  have ha2 : a/2 < z.re := by
    have H' := (lt_min_iff.mp (Metric.mem_ball.mp hz)).1
    rw [dist_eq_norm] at H'
    have h' := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt H')).1
    simp only [Complex.sub_re, Complex.ofReal_re] at h'
    linarith
  refine ⟨by linarith, fun x hx => ?_⟩
  have hw := wp x
  have hx' := sqrt_nonneg x
  have hb' : 1 + √x ≤ (1 + 1/b) * exp (b*√x) := by
    have H1 := add_one_le_exp (b * √x)
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add (by linarith [mul_nonneg hb.le hx']) ((le_div_iff₀ hb).mpr (by linarith))
  have hvec : (1 + √x) * ‖vec s x z‖ ≤ K * momentWeight η x := by
    calc
      _ ≤ ((1 + 1/b) * exp (b*√x)) * (C * W x ^ 2 * exp (b * (1 + √x))) := by
        refine mul_le_mul hb' ((segment hs ha hb hx hz).trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right ((H x hx).trans (mul_le_mul_of_nonneg_left
          (by nlinarith [w1 x] : W x ≤ W x ^ 2) hC.le)) (exp_pos _).le
      _ = _ := by
        unfold K momentWeight
        rw [show b * (1 + √x) = b + b*√x by ring, exp_add,
          show η * √x = b*√x + b*√x by unfold b; ring, exp_add]
        ring
  have h0 := mul_nonneg (by positivity : 0 ≤ 1 + √x) (norm_nonneg (vec s x z))
  simp only [mul_assoc (1 + 2/a) K]
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left (h0.trans hvec)
      (le_add_of_nonneg_right (by positivity)))
    refine le_trans ?_ ((le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans hvec)
    rw [vecNorm s hx]
    exact le_max_left _ _
  · rw [norm_div]
    have hn := ha2.trans_le (Complex.re_le_norm z)
    have h' : ‖V s (z*x)‖ ≤ K * momentWeight η x := by
      refine le_trans ?_ hvec
      rw [mul_comm (1 + √x), ← div_le_iff₀ (by positivity : 0 < 1 + √x), vecNorm s hx]
      exact le_max_right _ _
    calc
      _ ≤ (K * momentWeight η x) / (a/2) := by gcongr; exact h0.trans hvec
      _ = (2/a) * (K * momentWeight η x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (h0.trans hvec)


private def transform (h : ℝ → ℝ) (s a : ℝ) := ∫ x in Ioi 0, h x * u s (a*x)

private lemma analyticTransform {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h) {s : ℝ} (hs : |s| = 1) :
    AnalyticOnNhd ℝ (transform h s) (Ioi 0) := by
  intro a ha
  obtain ⟨η,he,hi⟩ := hi
  obtain ⟨S,hS,haS,C,H⟩ := localBound hs ha he
  let F (z : ℂ) (x : ℝ) := (h x : ℂ) * U s (z*x)
  let G (z : ℂ) (x : ℝ) := (h x : ℂ) * (V s (z*x) / z)
  let J (z : ℂ) := ∫ x in Ioi 0, F z x
  let g (x : ℝ) := C * (h x * momentWeight η x)
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [IntegrableOn, g, momentWeight, W, ← mul_assoc] using hi.const_mul C
  have hm (z : ℂ) (hz : z ∈ S) : ContinuousOn (F z) (Ioi 0) ∧ ContinuousOn (G z) (Ioi 0) := by
    have hu : ∀ x ∈ Ioi (0 : ℝ), 0 < (z*x).re := fun x hx => by
      simpa using mul_pos (H z hz).1 (show 0 < x from hx)
    have h₁ := Complex.continuous_ofReal.comp_continuousOn hc
    have h₂ : Continuous (fun x : ℝ => z*x) := continuous_const.mul Complex.continuous_ofReal
    constructor
    · exact h₁.mul fun x hx => ((systemC s (hu x hx)).1.continuousAt.comp (f := fun x : ℝ => z*x)
        (h₂.continuousAt (x := x))).continuousWithinAt
    · exact h₁.mul ((show ContinuousOn (fun x : ℝ => V s (z*x)) (Ioi 0) from
        fun x hx => ((systemC s (hu x hx)).2.continuousAt.comp (f := fun x : ℝ => z*x)
          (h₂.continuousAt (x := x))).continuousWithinAt).div_const _)
  have hbound (z : ℂ) (hz : z ∈ S) (x : ℝ) (hx : 0 < x) :
      ‖F z x‖ ≤ g x ∧ ‖G z x‖ ≤ g x := by
    simp only [F, G, g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp x hx),
      mul_left_comm C (h x)]
    exact ⟨mul_le_mul_of_nonneg_left ((H z hz).2 x hx).1 (hp x hx).le,
      mul_le_mul_of_nonneg_left ((H z hz).2 x hx).2 (hp x hx).le⟩
  have hd : DifferentiableOn ℂ J S := by
    intro z hz
    have hiF : IntegrableOn (F z) (Ioi 0) :=
      hg.mono' ((hm z hz).1.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hbound z hz x hx).1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (hS.mem_nhds hz) ?_ hiF ((hm z hz).2.aestronglyMeasurable measurableSet_Ioi)
      ?_ hg ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [hS.mem_nhds hz] with w hw using
        (hm w hw).1.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
        fun w hw => (hbound w hw x hx).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
        fun w hw => ((scaledC s hx (H w hw).1).1.const_mul (h x : ℂ))
  have hJ : AnalyticAt ℝ J (a : ℂ) := (hd.analyticAt (hS.mem_nhds haS)).restrictScalars
  have hJ' : AnalyticAt ℝ (fun t : ℝ => (J t).re) a :=
    (Complex.reCLM.analyticAt _).comp (f := fun t : ℝ => J t)
      (hJ.comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt a))
  refine hJ'.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
  change (∫ x in Ioi 0, F t x).re = _
  have E : (∫ x in Ioi 0, F t x) = (transform h s t : ℂ) := by
    rw [transform, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp only [F]
    rw [← Complex.ofReal_mul, ur s (mul_pos ht hx), Complex.ofReal_mul]
  rw [E, Complex.ofReal_re]


private lemma uCont (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x => u s (a*x)) (Ioi 0) := by
  intro x hx
  exact ((system s (mul_pos ha hx)).1.continuousAt.comp (f := fun t => a*t)
    (continuousAt_const.mul (continuousAt_id' x))).continuousWithinAt

private lemma inputCont {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x => besselInput (a*x)) (Ioi 0) := by
  have ha' : 0 < 4*a := by positivity
  refine ((continuousOn_const (c := 4/π)).mul ((uCont 1 ha').add (uCont (-1) ha'))).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.add_apply, input (mul_pos ha hx), ← mul_assoc 4 a x]

private lemma inputBound :
    ∃ C : ℝ, 0 < C ∧ ∀ a x : ℝ, 0 < a → 0 < x →
      |besselInput (a*x)| ≤ C * W a * W x := by
  obtain ⟨B,hB,H⟩ := bounds (s := 1) (by norm_num)
  obtain ⟨D,hD,G⟩ := bounds (s := -1) (by norm_num)
  have hw := wp 4
  refine ⟨4/π * (B+D) * W 4, by positivity, fun a x ha hx => ?_⟩
  have hax := mul_pos ha hx
  have h4 : 0 < 4 * (a*x) := by positivity
  rw [input hax, abs_mul, abs_of_pos (by positivity : 0 < 4/π)]
  calc
    _ ≤ 4/π * (B * W (4*(a*x)) + D * W (4*(a*x))) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (H _ h4).1 (G _ h4).1)) (by positivity)
    _ = 4/π * (B+D) * W (4*(a*x)) := by ring
    _ ≤ 4/π * (B+D) * (W 4 * (W a * W x)) :=
      mul_le_mul_of_nonneg_left ((wmul (by norm_num) hax).trans
        (mul_le_mul_of_nonneg_left (wmul ha hx) hw.le)) (by positivity)
    _ = _ := by ring

private lemma wTop : Tendsto W (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  exact Eventually.of_forall fun x => (neg_le_abs (log x)).trans
    (le_add_of_nonneg_left zero_le_one)

private lemma uLimit (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a => u s (a*x) / W a) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h0 : Tendsto (fun a : ℝ => a*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) from tendsto_id)
      (s := Ioi 0)).mul_const x
  have hl : Tendsto (fun a => l (a*x) / W a) (𝓝[>] 0) (𝓝 (-1/2)) := by
    have H := ((tendsto_const_nhds (x := l x + 1/2)).div_atTop wTop).sub_const (1/2)
    rw [zero_sub, ← neg_div] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with a ha ha1
    have hwa := (wp a).ne'
    rw [l, l, log_mul (show 0 < a from ha).ne' hx.ne']
    field_simp
    rw [W, abs_of_nonpos (log_nonpos (le_of_lt ha) (le_of_lt ha1))]
    ring
  have hA := (ea s).cont.continuousAt.tendsto.comp h0
  have hB := (eb s).cont.continuousAt.tendsto.comp h0
  have hA0 : p (A s) 0 = 1 := by
    rw [p, ((ea s).rs _).tsum_eq_zero_add]
    simp [A]
  rw [hA0] at hA
  have H := (hB.div_atTop wTop).sub (hl.mul hA)
  norm_num at H
  refine H.congr' (Eventually.of_forall fun a => ?_)
  simp only [u]
  ring

private lemma inputLimit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a => besselInput (a*x) / W a) (𝓝[>] 0) (𝓝 (4/π)) := by
  have hx' : 0 < 4*x := by positivity
  have H := ((uLimit 1 hx').add (uLimit (-1) hx')).const_mul (4/π)
  norm_num at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [input (mul_pos ha hx), mul_left_comm 4 a x]
  ring


private def LI (f : ℝ → ℝ) :=
  ContinuousOn f (Ioi 0) ∧ IntegrableOn (fun x => |f x| * W x) (Ioi 0)

private lemma liMul {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {C : ℝ}
    (H : ∀ x, 0 < x → |f x| ≤ C * W x) : LI (fun x => h x * f x) := by
  obtain ⟨η,he,hi⟩ := hi
  have hw : ContinuousOn W (Ioi 0) := continuousOn_const.add
    ((continuousOn_id (s := Ioi (0 : ℝ))).log (fun x hx => (show 0 < x from hx).ne')).abs
  refine ⟨hc.mul hf, (hi.const_mul C).mono'
    (((hc.mul hf).abs.mul hw).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hh := hp x hx
  have hxw := wp x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hxw.le), abs_mul,
    abs_of_pos hh]
  calc
    _ ≤ h x * (C * W x) * W x := by gcongr; exact H x hx
    _ = C * (h x * (1 + |log x|)^2) := by unfold W; ring
    _ ≤ _ := by
      rw [← mul_assoc C _ (exp _)]
      have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H x hx)) hxw
      exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

private lemma liSelf {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h) : LI h := by
  simpa using liMul hc hp hi (continuousOn_const (c := (1 : ℝ))) (C := 1)
    (fun x _ => by simpa using w1 x)

private lemma LI.integrable {f} (h : LI f) : IntegrableOn f (Ioi 0) := by
  refine h.2.mono' (h.1.aestronglyMeasurable measurableSet_Ioi) ?_
  exact Eventually.of_forall fun x => le_mul_of_one_le_right (abs_nonneg _) (w1 x)

private lemma LI.prod {f g : ℝ → ℝ} (h : LI f) (hg : ContinuousOn g (Ioi 0))
    {C : ℝ} (H : ∀ x, 0 < x → |g x| ≤ C * W x) :
    IntegrableOn (fun x => f x * g x) (Ioi 0) := by
  refine (h.2.const_mul C).mono' ((h.1.mul hg).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (H x hx) (abs_nonneg _)

private def integralF (f : ℝ → ℝ) (a : ℝ) := ∫ x in Ioi 0, f x * besselInput (a*x)

private lemma liLimit {f : ℝ → ℝ} (h : LI f) :
    Tendsto (fun a => integralF f a / W a) (𝓝[>] 0)
      (𝓝 ((∫ x in Ioi 0, f x) * (4/π))) := by
  obtain ⟨C,_,H⟩ := inputBound
  unfold integralF
  simp_rw [← integral_div, ← integral_mul_const, mul_div_assoc]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (h.2.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using
      (h.1.mul ((inputCont ha).div_const _)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (wp a), mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (wp a)).mpr ?_) (abs_nonneg _)
    exact (H a x ha hx).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
      (inputLimit hx).const_mul (f x)


private lemma analyticF {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h) :
    AnalyticOnNhd ℝ (integralF h) (Ioi 0) := by
  have hh := liSelf hc hp hi
  intro a ha
  have h4 : AnalyticAt ℝ (fun t : ℝ => 4*t) a := analyticAt_const.mul analyticAt_id
  have A (s : ℝ) (hs : |s| = 1) : AnalyticAt ℝ (fun t => transform h s (4*t)) a :=
    (analyticTransform hc hp hi hs (4*a) (mul_pos (by norm_num : (0 : ℝ) < 4) ha)).comp
      (f := fun t => 4*t) h4
  refine ((analyticAt_const (v := 4/π)).mul
    ((A 1 (by norm_num)).add (A (-1) (by norm_num)))).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
  have ht4 : 0 < 4*t := mul_pos (by norm_num : (0 : ℝ) < 4) ht
  have I (s : ℝ) (hs : |s| = 1) : IntegrableOn (fun x => h x * u s (4*t*x)) (Ioi 0) := by
    obtain ⟨C,hC,H⟩ := bounds hs
    apply hh.prod (uCont s ht4) (C := C * W (4*t))
    intro x hx
    rw [mul_assoc C]
    exact (H _ (mul_pos ht4 hx)).1.trans (mul_le_mul_of_nonneg_left (wmul ht4 hx) hC.le)
  change 4/π * (transform h 1 (4*t) + transform h (-1) (4*t)) = integralF h t
  unfold transform integralF
  rw [← integral_add (I 1 (by norm_num)) (I (-1) (by norm_num)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [input (mul_pos ht hx), ← mul_assoc 4 t x]
  ring

private lemma nonzeroF {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, r < b ∧ integralF h b ≠ 0 := by
  have hh := liSelf hc hp hi
  have pos : 0 < ∫ x in Ioi 0, h x := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hh.integrable).mpr
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support h := fun x hx => (hp x hx).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      exact isOpen_Ioi.measure_pos volume (nonempty_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hp x hx).le
  by_contra! hzero
  have E : EqOn (integralF h) (fun _ => 0) (Ioi 0) := by
    refine (analyticF hc hp hi).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) (convex_Ioi _).isPreconnected
      (show r+1 ∈ Ioi (0 : ℝ) by simp; linarith) ?_
    filter_upwards [lt_mem_nhds (show r < r+1 by linarith)] with b hb using hzero b hb
  have ht : Tendsto (fun a => integralF h a / W a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha using by rw [E ha, zero_div]
  exact (show 0 < (∫ x in Ioi 0, h x) * (4/π) by positivity).ne
    (tendsto_nhds_unique ht (liLimit hh))


private lemma generalWeight (h : ℝ → ℝ) (hc : ContinuousOn h (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < h x) (hi : weightedIntegrable h) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      IntegrableOn (fun x => h x * besselInput (a*x) * besselInput (b*x)) (Ioi 0)) ∧
    ∀ R M : ℝ, 0 < R → 0 < M → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ R < |√a - √b| ∧
      M < |weightedKernel h a b| := by
  obtain ⟨C,_,H⟩ := inputBound
  have I (b : ℝ) (hb : 0 < b) : LI (fun x => h x * besselInput (b*x)) :=
    liMul hc hp hi (inputCont hb) (C := C * W b) (fun x hx => H b x hb hx)
  constructor
  · intro a b ha hb
    exact (I a ha).prod (inputCont hb) (C := C * W b) (fun x hx => H b x hb hx)
  intro R M hR _
  obtain ⟨b,hb,hb'⟩ := nonzeroF hc hp hi (show 0 < (R+1)^2 by positivity)
  have hb0 : 0 < b := by linarith [sq_nonneg (R+1)]
  have Hlim : Tendsto (fun a => |weightedKernel h a b|) (𝓝[>] 0) atTop := by
    have Hpos : 0 < |integralF h b * (4/π)| := abs_pos.mpr (mul_ne_zero hb' (by positivity))
    refine ((liLimit (I b hb0)).abs.pos_mul_atTop Hpos wTop).congr' ?_
    refine Eventually.of_forall fun a => ?_
    have e : integralF (fun x => h x * besselInput (b*x)) a = weightedKernel h a b := by
      unfold integralF weightedKernel
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    dsimp only
    rw [e, abs_div, abs_of_pos (wp a), div_mul_cancel₀ _ (wp a).ne']
  have h0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨a,ha,ha1,hM⟩ := (h0.and (h1.and (Hlim.eventually (eventually_gt_atTop M)))).exists
  refine ⟨a,b,ha,hb0,?_,hM⟩
  have h₁ : √a < 1 := by simpa using sqrt_lt_sqrt (le_of_lt ha) ha1
  have h₂ : R + 1 < √b := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ R + 1)] using sqrt_lt_sqrt (sq_nonneg (R + 1)) hb
  linarith [neg_le_abs (√a - √b)]


-- A growth condition closed under sums and products on the positive half-line.
private def T (x : ℝ) := x + x⁻¹

private def Growth (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 < x → |f x| ≤ C * exp (ε * T x)

private lemma tp {x : ℝ} (hx : 0 < x) : 0 < T x := by unfold T; positivity

private lemma Growth.add {f g} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun ε he => ?_⟩
  obtain ⟨C,hC,H⟩ := hf.2 ε he
  obtain ⟨D,hD,G⟩ := hg.2 ε he
  refine ⟨C+D, by positivity, fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (H x hx) (G x hx))

private lemma Growth.mul {f g} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun ε he => ?_⟩
  obtain ⟨C,hC,H⟩ := hf.2 _ (half_pos he)
  obtain ⟨D,hD,G⟩ := hg.2 _ (half_pos he)
  refine ⟨C*D, by positivity, fun x hx => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (H x hx) (G x hx) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, ← add_mul, add_halves]

private lemma Growth.mono {f g} (hg : Growth g) (hf : ContinuousOn f (Ioi 0))
    (h : ∀ x, 0 < x → |f x| ≤ g x) : Growth f := by
  refine ⟨hf, fun ε he => ?_⟩
  obtain ⟨C,hC,H⟩ := hg.2 ε he
  exact ⟨C, hC, fun x hx => (h x hx).trans ((le_abs_self _).trans (H x hx))⟩

private lemma gConst (c : ℝ) : Growth (fun _ => c) := by
  refine ⟨continuousOn_const, fun ε he => ⟨|c|+1, by positivity, fun x hx => ?_⟩⟩
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right
    (by positivity) (one_le_exp (mul_nonneg he.le (tp hx).le)))

private lemma gT : Growth T := by
  refine ⟨continuousOn_id.add ((continuousOn_id (s := Ioi (0 : ℝ))).inv₀
    (fun x hx => (show 0 < x from hx).ne')), fun ε he => ⟨ε⁻¹, by positivity, fun x hx => ?_⟩⟩
  rw [abs_of_pos (tp hx), inv_mul_eq_div, le_div_iff₀ he, mul_comm]
  linarith [add_one_le_exp (ε * T x)]

private lemma gX : Growth (fun x => x) := by
  refine gT.mono continuousOn_id fun x hx => ?_
  rw [abs_of_pos hx, T]
  exact le_add_of_nonneg_right (by positivity)

private lemma gInv : Growth (fun x => x⁻¹) := by
  refine gT.mono (continuousOn_id.inv₀ (fun x hx => (show (0 : ℝ) < x from hx).ne')) fun x hx => ?_
  rw [abs_of_pos (by positivity : 0 < x⁻¹), T]
  exact le_add_of_nonneg_left hx.le

private lemma sqrtBound {x : ℝ} (hx : 0 < x) : √x ≤ 1 + x := by
  nlinarith [sq_sqrt hx.le, sq_nonneg (√x - 1)]

private lemma gW : Growth W := by
  refine ((gConst 1).add gT).mono (continuousOn_const.add
    ((continuousOn_id (s := Ioi (0 : ℝ))).log
      (fun x hx => (show 0 < x from hx).ne')).abs) fun x hx => ?_
  rw [abs_of_pos (wp x), W, T]
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hi
  exact add_le_add_right (abs_le.mpr ⟨by linarith, by
    linarith [log_le_sub_one_of_pos hx, inv_pos.mpr hx]⟩) _

private lemma smooth : ContDiffOn ℝ ∞ smoothWeight (Ioi 0) := by
  unfold smoothWeight
  exact (contDiffOn_id.neg.sub (contDiffOn_const.div contDiffOn_id
    (fun x hx => (show (0 : ℝ) < x from hx).ne'))).exp

private lemma sw (x : ℝ) : smoothWeight x = exp (-T x) := by
  rw [smoothWeight, T, one_div, neg_add, sub_eq_add_neg]

private lemma swPos (x : ℝ) : 0 < smoothWeight x := exp_pos _

private lemma Growth.fast {f} (hf : Growth f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 0 < x →
      |smoothWeight x * f x| ≤ C * exp (-(3/4) * T x) := by
  obtain ⟨C,hC,H⟩ := hf.2 (1/4) (by norm_num)
  refine ⟨C,hC,fun x hx => ?_⟩
  rw [abs_mul, abs_of_pos (swPos x), sw]
  refine (mul_le_mul_of_nonneg_left (H x hx) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add]
  ring_nf

private lemma Growth.int {f} (hf : Growth f) :
    IntegrableOn (fun x => smoothWeight x * f x) (Ioi 0) := by
  obtain ⟨C,hC,H⟩ := hf.fast
  refine ((integrableOn_exp_mul_Ioi (by norm_num : -(3/4 : ℝ) < 0) 0).const_mul C).mono'
    ((smooth.continuousOn.mul hf.1).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  refine (H x hx).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
  unfold T
  linarith [inv_pos.mpr (show 0 < x from hx)]

private lemma Growth.lim {f} (hf : Growth f) {l : Filter ℝ}
    (hl : ∀ᶠ x in l, 0 < x) (ht : Tendsto T l atTop) :
    Tendsto (fun x => smoothWeight x * f x) l (𝓝 0) := by
  obtain ⟨C,_,H⟩ := hf.fast
  have he := tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by norm_num : -(3/4 : ℝ) < 0))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x => C * exp (-(3/4) * T x)) l (𝓝 0)
    by simpa using he.const_mul C)
  exact hl.mono H


private lemma swMoment : weightedIntegrable smoothWeight := by
  refine ⟨1/2, by norm_num, ?_⟩
  obtain ⟨C,hC,H⟩ := (gW.mul gW).fast
  have hc : ContinuousOn (fun x => exp (1/2 * √x)) (Ioi (0 : ℝ)) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1/4 : ℝ) < 0) 0).const_mul
    (C * exp (1/2))).mono' (((smooth.continuousOn.mul (gW.1.pow 2)).mul hc
      ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change |smoothWeight x * W x ^ 2 * exp (1/2 * √x)| ≤ C * exp (1/2) * exp (-(1/4) * x)
  rw [abs_mul, abs_of_pos (exp_pos _), sq]
  refine (mul_le_mul_of_nonneg_right (H x hx) (exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc C, ← exp_add, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le
  unfold T
  linarith [sqrtBound hx, inv_pos.mpr (show 0 < x from hx)]

-- Finite Laurent polynomial multiples of the fixed weight.
private inductive Test : (ℝ → ℝ) → Prop
  | base : Test smoothWeight
  | add {f g} : Test f → Test g → Test (fun x => f x + g x)
  | scale (c : ℝ) {f} : Test f → Test (fun x => c * f x)
  | mulX {f} : Test f → Test (fun x => x * f x)
  | invX {f} : Test f → Test (fun x => x⁻¹ * f x)

private lemma Test.rep {f} (h : Test f) :
    ∃ p, Growth p ∧ ∀ x, f x = smoothWeight x * p x := by
  induction h with
  | base => exact ⟨_, gConst 1, fun _ => (mul_one _).symm⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p,hp,H⟩ := h₁
    obtain ⟨q,hq,G⟩ := h₂
    exact ⟨_, hp.add hq, fun x => by dsimp only; rw [H, G, mul_add]⟩
  | scale c _ ih =>
    obtain ⟨p,hp,H⟩ := ih
    exact ⟨_, (gConst c).mul hp, fun x => by dsimp only; rw [H, mul_left_comm]⟩
  | mulX _ ih =>
    obtain ⟨p,hp,H⟩ := ih
    exact ⟨_, gX.mul hp, fun x => by dsimp only; rw [H, mul_left_comm]⟩
  | invX _ ih =>
    obtain ⟨p,hp,H⟩ := ih
    exact ⟨_, gInv.mul hp, fun x => by dsimp only; rw [H, mul_left_comm]⟩

private def Diff (f g : ℝ → ℝ) := ∀ x, 0 < x → HasDerivAt f (g x) x

private lemma Test.diff {f} (h : Test f) : ∃ g, Test g ∧ Diff f g := by
  induction h with
  | base =>
    refine ⟨_, (Test.base.scale (-1)).add Test.base.invX.invX, fun x hx => ?_⟩
    have d := ((hasDerivAt_id' x).neg.sub
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.ne')).exp
    refine d.congr_deriv ?_
    unfold smoothWeight
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
    ring
  | add _ _ ih ig =>
    obtain ⟨p,hp,H⟩ := ih
    obtain ⟨q,hq,G⟩ := ig
    exact ⟨_, hp.add hq, fun x hx => (H x hx).add (G x hx)⟩
  | scale c _ ih =>
    obtain ⟨p,hp,H⟩ := ih
    exact ⟨_, hp.scale c, fun x hx => (H x hx).const_mul c⟩
  | mulX hf ih =>
    obtain ⟨p,hp,H⟩ := ih
    exact ⟨_, hf.add hp.mulX, fun x hx =>
      ((hasDerivAt_id' x).mul (H x hx)).congr_deriv (by rw [one_mul])⟩
  | invX hf ih =>
    obtain ⟨p,hp,H⟩ := ih
    refine ⟨_, (hf.invX.invX.scale (-1)).add hp.invX, fun x hx => ?_⟩
    refine (((hasDerivAt_id' x).inv hx.ne').mul (H x hx)).congr_deriv ?_
    rw [Pi.inv_apply]
    ring

private lemma Test.int {f p} (hf : Test f) (hp : Growth p) :
    IntegrableOn (fun x => f x * p x) (Ioi 0) := by
  obtain ⟨q,hq,H⟩ := hf.rep
  simpa only [H, mul_assoc] using (hq.mul hp).int

private lemma Test.lim {f p} (hf : Test f) (hp : Growth p) {l : Filter ℝ}
    (hl : ∀ᶠ x in l, 0 < x) (ht : Tendsto T l atTop) :
    Tendsto (fun x => f x * p x) l (𝓝 0) := by
  obtain ⟨q,hq,H⟩ := hf.rep
  simpa only [H, mul_assoc] using (hq.mul hp).lim hl ht


private def Wave (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  Growth f ∧ Growth g ∧ Diff f (fun x => g x / x) ∧ Diff g (fun x => a * f x)

private lemma wave {s a : ℝ} (hs : |s| = 1) (ha : 0 < a) :
    Wave (s*a) (fun x => u s (a*x)) (fun x => v s (a*x)) := by
  obtain ⟨C,hC,H⟩ := bounds hs
  have du (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x => u s (a*x)) (v s (a*x)/x) x := by
    have d := HasDerivAt.comp (h := fun y => a*y) x (system s (mul_pos ha hx)).1
      ((hasDerivAt_id' x).const_mul a)
    exact d.congr_deriv (by field_simp)
  have dv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x => v s (a*x)) (s*a*u s (a*x)) x := by
    have d := HasDerivAt.comp (h := fun y => a*y) x (system s (mul_pos ha hx)).2
      ((hasDerivAt_id' x).const_mul a)
    exact d.congr_deriv (by ring)
  refine ⟨?_, ?_, du, dv⟩
  · apply ((gConst C).mul ((gConst (W a)).mul gW)).mono (uCont s ha)
    intro x hx
    exact (H _ (mul_pos ha hx)).1.trans (mul_le_mul_of_nonneg_left (wmul ha hx) hC.le)
  · apply (((gConst 1).add ((gConst 1).add ((gConst a).mul gX))).mul
      ((gConst C).mul ((gConst (W a)).mul gW))).mono
      (fun x hx => (dv x hx).continuousAt.continuousWithinAt)
    intro x hx
    refine (H _ (mul_pos ha hx)).2.1.trans ?_
    exact mul_le_mul (add_le_add_right (sqrtBound (mul_pos ha hx)) _)
      (mul_le_mul_of_nonneg_left (wmul ha hx) hC.le)
      (mul_nonneg hC.le (wp _).le) (by positivity)

private lemma prodDiff {a b : ℝ} {f g h k} (w : Wave a f g) (w' : Wave b h k) :
    let P x := f x * h x
    let Q x := g x * h x - f x * k x
    let R x := g x * h x + f x * k x
    let S x := g x * k x
    Diff P (fun x => R x / x) ∧ Diff Q (fun x => (a-b) * P x) ∧
    Diff R (fun x => (a+b) * P x + 2 * S x / x) ∧
    Diff S (fun x => ((a+b)*R x - (a-b)*Q x) / 2) := by
  obtain ⟨_,_,df,dg⟩ := w
  obtain ⟨_,_,dh,dk⟩ := w'
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((df x hx).mul (dh x hx)).congr_deriv (by ring)
  · exact (((dg x hx).mul (dh x hx)).sub ((df x hx).mul (dk x hx))).congr_deriv (by ring)
  · exact (((dg x hx).mul (dh x hx)).add ((df x hx).mul (dk x hx))).congr_deriv (by ring)
  · exact ((dg x hx).mul (dk x hx)).congr_deriv (by ring)


private lemma integrateDiff {f g : ℝ → ℝ} (hd : Diff f g) (hi : IntegrableOn g (Ioi 0))
    (hl : ∀ l : Filter ℝ, (∀ᶠ x in l, 0 < x) → Tendsto T l atTop → Tendsto f l (𝓝 0)) :
    ∫ x in Ioi 0, g x = 0 := by
  have h₀ : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x in atTop, (0 : ℝ) < x := eventually_gt_atTop _
  have H₀ := hl _ h₀ (tendsto_atTop_mono' _ (h₀.mono fun x hx =>
    le_add_of_nonneg_left hx.le) tendsto_inv_nhdsGT_zero)
  have H₁ := hl _ h₁ (tendsto_atTop_mono' _ (h₁.mono fun x hx =>
    le_add_of_nonneg_right (inv_pos.mpr hx).le) tendsto_id)
  have H := integral_Ioi_deriv_mul_eq_sub (u := f) (u' := g) (v := fun _ => (1 : ℝ))
    (v' := fun _ => (0 : ℝ)) (a := 0) (a' := 0) (b' := 0) hd
    (fun x _ => hasDerivAt_const _ _) (by simpa [Pi.mul_def, Pi.add_def] using hi)
    (by simpa [Pi.mul_def] using H₀) (by simpa [Pi.mul_def] using H₁)
  simpa using H

private def pairing (φ p : ℝ → ℝ) := ∫ x in Ioi 0, φ x * p x

-- A primitive for the difference between the two sides of the recurrence.
private lemma recurrence {a b : ℝ} {φ φ₁ φ₂ θ η ζ p q r s : ℝ → ℝ}
    (hφ : Test φ) (h₁ : Test φ₁) (h₂ : Test φ₂) (hθ : Test θ) (hη : Test η) (hζ : Test ζ)
    (dφ : Diff φ φ₁) (d₁ : Diff φ₁ φ₂)
    (dθ : Diff (fun x => x * φ₁ x) θ) (dη : Diff (fun x => x * φ₂ x) η)
    (dζ : Diff (fun x => x * η x) ζ)
    (hp : Growth p) (hq : Growth q) (hr : Growth r) (hs : Growth s)
    (dp : Diff p (fun x => r x / x)) (dq : Diff q (fun x => (a-b)*p x))
    (dr : Diff r (fun x => (a+b)*p x + 2*s x/x))
    (ds : Diff s (fun x => ((a+b)*r x - (a-b)*q x)/2)) :
    (a-b)^2 * pairing φ p =
      (a+b) * pairing (fun x => θ x + x * φ₂ x) p - pairing ζ p := by
  let F x := (a-b) * (φ x * q x) + 2 * (φ₁ x * s x) - x * φ₂ x * r x -
    (a+b) * (x * φ₁ x * p x) + x * η x * p x
  let G x := (a-b)^2 * (φ x * p x) - (a+b) * ((θ x + x * φ₂ x) * p x) + ζ x * p x
  have hd : Diff F G := by
    intro x hx
    have H := ((((((dφ x hx).mul (dq x hx)).const_mul (a-b)).add
      (((d₁ x hx).mul (ds x hx)).const_mul 2)).sub ((dη x hx).mul (dr x hx))).sub
      (((dθ x hx).mul (dp x hx)).const_mul (a+b))).add ((dζ x hx).mul (dp x hx))
    refine H.congr_deriv ?_
    unfold G
    field_simp
    ring
  have I := (hφ.int hp).const_mul ((a-b)^2)
  have J := ((hθ.add h₂.mulX).int hp).const_mul (a+b)
  have K := hζ.int hp
  have H := integrateDiff hd ((I.sub J).add K) (by
    intro l hl ht
    have H₁ := (hφ.lim hq hl ht).const_mul (a-b)
    have H₂ := (h₁.lim hs hl ht).const_mul 2
    have H₃ := h₂.mulX.lim hr hl ht
    have H₄ := (h₁.mulX.lim hp hl ht).const_mul (a+b)
    have H₅ := hη.mulX.lim hp hl ht
    simpa only [F, mul_zero, add_zero, sub_zero] using
      ((((H₁.add H₂).sub H₃).sub H₄).add H₅))
  unfold G at H
  have IJ := I.sub J
  rw [Pi.sub_def] at IJ
  rw [integral_add IJ K, integral_sub I J, integral_const_mul, integral_const_mul] at H
  unfold pairing
  linarith


private lemma Test.step {φ} (hf : Test φ) :
    ∃ ψ χ, Test ψ ∧ Test χ ∧ ∀ {a b : ℝ} {f g h k : ℝ → ℝ},
      Wave a f g → Wave b h k →
      (a-b)^2 * pairing φ (fun x => f x * h x) =
        (a+b) * pairing ψ (fun x => f x * h x) - pairing χ (fun x => f x * h x) := by
  obtain ⟨φ₁,h₁,dφ⟩ := hf.diff
  obtain ⟨φ₂,h₂,d₁⟩ := h₁.diff
  obtain ⟨θ,hθ,dθ⟩ := h₁.mulX.diff
  obtain ⟨η,hη,dη⟩ := h₂.mulX.diff
  obtain ⟨ζ,hζ,dζ⟩ := hη.mulX.diff
  refine ⟨_, _, hθ.add h₂.mulX, hζ, ?_⟩
  intro a b f g h k w w'
  obtain ⟨dp,dq,dr,ds⟩ := prodDiff w w'
  have Hg := w.2.1.mul w'.1
  have Hf := w.1.mul w'.2.1
  have Hq : Growth (fun x => g x * h x - f x * k x) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using Hg.add ((gConst (-1)).mul Hf)
  exact recurrence hf h₁ h₂ hθ hη hζ dφ d₁ dθ dη dζ (w.1.mul w'.1) Hq
    (Hg.add Hf) (w.2.1.mul w'.2.1) dp dq dr ds

private def Y (s a x : ℝ) := u s (4*a*x)
private def Z (s a x : ℝ) := v s (4*a*x)

private lemma waveY {s a : ℝ} (hs : |s| = 1) (ha : 1 ≤ a) :
    Wave (s*(4*a)) (Y s a) (Z s a) :=
  wave hs (by linarith : 0 < 4*a)

private lemma uniformY {s : ℝ} (hs : |s| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a x : ℝ, 1 ≤ a → 0 < x → |Y s a x| ≤ C * W x := by
  obtain ⟨C,hC,H⟩ := bounds hs
  refine ⟨C,hC,fun a x ha hx => ?_⟩
  have hax : x ≤ 4*a*x := le_mul_of_one_le_left hx.le (by linarith)
  have hy := hx.trans_le hax
  rcases le_total 1 (4*a*x) with h | h
  · exact ((H _ hy).2.2 h).trans (le_mul_of_one_le_right hC.le (w1 _))
  · refine (H _ hy).1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [W, W, abs_of_nonpos (log_nonpos hy.le h), abs_of_nonpos (log_nonpos hx.le
      (hax.trans h))]
    gcongr

private def cross (s t a b x : ℝ) := Y s a x * Y t b x

private lemma uniformPair {s t : ℝ} (hs : |s| = 1) (ht : |t| = 1) {φ} (hf : Test φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → |pairing φ (cross s t a b)| ≤ C := by
  obtain ⟨A,hA,H⟩ := uniformY hs
  obtain ⟨B,hB,G⟩ := uniformY ht
  obtain ⟨p,hp,E⟩ := hf.rep
  let g x := smoothWeight x * (|p x| * (A * W x * (B * W x)))
  have hp' : Growth (fun x => |p x|) := by
    refine ⟨hp.1.abs, ?_⟩
    simpa only [abs_abs] using hp.2
  have hg : IntegrableOn g (Ioi 0) :=
    (hp'.mul (((gConst A).mul gW).mul ((gConst B).mul gW))).int
  refine ⟨|(∫ x in Ioi 0, g x)|+1, by positivity, fun a b ha hb => ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  unfold pairing
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  dsimp only [g, cross]
  rw [E, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (swPos x), abs_mul, mul_assoc]
  have hw := wp x
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (H a x ha hx) (G b x hb hx) (abs_nonneg _) (by positivity))
      (abs_nonneg _)) (swPos x).le


private lemma gap {a b L M : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hL : |L| = 4*a) (hM : |M| = 4*b) :
    (1 + |L+M|) * |√a - √b| ^ 2 ≤ (L-M)^2 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h₁ : 1 + |L+M| ≤ (4 * (√a + √b))^2 := by
    nlinarith [abs_add_le L M, sq_sqrt ha0, sq_sqrt hb0, mul_nonneg (sqrt_nonneg a)
      (sqrt_nonneg b)]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
  rw [sq_abs, ← mul_pow]
  have E : 4 * (√a + √b) * (√a - √b) = |L| - |M| := by
    rw [hL, hM, mul_assoc, ← sq_sub_sq, sq_sqrt ha0, sq_sqrt hb0]
    ring
  rw [E]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)

private lemma nextBound {L M X Y Z d : ℝ}
    (h : (L-M)^2 * X = (L+M)*Y - Z) (hg : (1 + |L+M|)*d^2 ≤ (L-M)^2) :
    |X| * (1+d) ≤ 2*|X| + |Y| + |Z| := by
  have H : d^2 * |X| ≤ |Y| + |Z| := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + |L+M| by positivity)
    calc
      _ = (1 + |L+M|)*d^2 * |X| := by ring
      _ ≤ (L-M)^2 * |X| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = |(L+M)*Y - Z| := by rw [← h, abs_mul, abs_of_nonneg (sq_nonneg (L-M))]
      _ ≤ _ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        nlinarith [abs_nonneg Y, mul_nonneg (abs_nonneg (L+M)) (abs_nonneg Z)]
  nlinarith [mul_nonneg (abs_nonneg X) (show 0 ≤ 1 - d + d^2 by
    nlinarith [sq_nonneg (d-1/2)])]

private lemma rapid {s t : ℝ} (hs : |s| = 1) (ht : |t| = 1) (n : ℕ) :
    ∀ {φ}, Test φ → ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      |pairing φ (cross s t a b)| * (1 + |√a - √b|)^n ≤ C := by
  induction n with
  | zero =>
    intro φ hf
    simpa using uniformPair hs ht hf
  | succ n ih =>
    intro φ hf
    obtain ⟨ψ,χ,hψ,hχ,H⟩ := hf.step
    obtain ⟨A,hA,h₁⟩ := ih hf
    obtain ⟨B,hB,h₂⟩ := ih hψ
    obtain ⟨C,hC,h₃⟩ := ih hχ
    refine ⟨2*A+B+C, by positivity, fun a b ha hb => ?_⟩
    have H₁ : |s * (4*a)| = 4*a := by rw [abs_mul, hs, one_mul, abs_of_pos (by linarith)]
    have H₂ : |t * (4*b)| = 4*b := by rw [abs_mul, ht, one_mul, abs_of_pos (by linarith)]
    have e := nextBound (H (waveY hs ha) (waveY ht hb)) (gap ha hb H₁ H₂)
    have E := mul_le_mul_of_nonneg_right e (show 0 ≤ (1 + |√a - √b|)^n by positivity)
    rw [pow_succ]
    unfold cross at *
    linarith only [E, h₁ a b ha hb, h₂ a b ha hb, h₃ a b ha hb]


private def piece (s t a b : ℝ) := pairing smoothWeight (cross s t a b)

private lemma splitKernel {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    weightedKernel smoothWeight a b = (4/π)^2 *
      (piece 1 1 a b + piece 1 (-1) a b + (piece (-1) 1 a b + piece (-1) (-1) a b)) := by
  let F (s t x : ℝ) := smoothWeight x * cross s t a b x
  have I (s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) : IntegrableOn (F s t) (Ioi 0) :=
    Test.base.int ((waveY hs ha).1.mul (waveY ht hb).1)
  have J (s : ℝ) (hs : |s| = 1) :
      IntegrableOn (fun x => F s 1 x + F s (-1) x) (Ioi 0) :=
    (I s 1 hs (by norm_num)).add (I s (-1) hs (by norm_num))
  have p : |(1 : ℝ)| = 1 := by norm_num
  have m : |(-1 : ℝ)| = 1 := by norm_num
  unfold piece pairing weightedKernel
  rw [← integral_add (I 1 1 p p) (I 1 (-1) p m),
    ← integral_add (I (-1) 1 m p) (I (-1) (-1) m m),
    ← integral_add (J 1 p) (J (-1) m), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  simp only [F, cross, Y, input (mul_pos ha0 hx0), input (mul_pos hb0 hx0), mul_assoc]
  ring

private lemma decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      |weightedKernel smoothWeight a b| ≤ C / (1 + |√a - √b|)^n := by
  have p : |(1 : ℝ)| = 1 := by norm_num
  have m : |(-1 : ℝ)| = 1 := by norm_num
  obtain ⟨A,hA,h₁⟩ := rapid p p n Test.base
  obtain ⟨B,hB,h₂⟩ := rapid p m n Test.base
  obtain ⟨C,hC,h₃⟩ := rapid m p n Test.base
  obtain ⟨D,hD,h₄⟩ := rapid m m n Test.base
  refine ⟨(4/π)^2 * (A+B+(C+D)), by positivity, fun a b ha hb => ?_⟩
  rw [le_div_iff₀ (by positivity), splitKernel ha hb, abs_mul, abs_of_nonneg (sq_nonneg (4/π)),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have H := (abs_add_le (piece 1 1 a b + piece 1 (-1) a b)
    (piece (-1) 1 a b + piece (-1) (-1) a b)).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  refine (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (1 + |√a - √b|)^n)).trans ?_
  rw [add_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (h₁ a b ha hb) (h₂ a b ha hb))
    (add_le_add (h₃ a b ha hb) (h₄ a b ha hb))

end OMA.P_mo_401871
end

open OMA.P_mo_401871

theorem OMA.solution : type_of% @OMA.S_mo_401871.main := by
  exact ⟨⟨smooth, fun x _ => swPos x, swMoment, decay⟩, generalWeight⟩
