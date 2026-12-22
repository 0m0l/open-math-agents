import OMAStatements.S_mo_369569
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-
Sun's two series for 1/π, MathOverflow 369569, Conjecture 5.1 (5.3–5.4).
Formalized by Codex for @antanairesis, 12 December 2026. This file uses the
two coefficient equations from the project's research checkpoints and the
rational curves of its December review. Gauss and the flux derivative adapt
the project's OEIS A181553 RealSeries and Flow proofs (Claude, Neon, Codex).
The packed arithmetic argument is inspired by the project's MO-491655
radix certificates and proved here for polynomials in one variable.

Reading guide
  Finish identifies the exact finite rows. Coeff to Sum prove convergence
  in total degree by two polynomial reflections and a finite maximum.
  Differentiate, Link, Matrix and Assemble put the sums on the four-variable
  system. System and Transfer compare that system with a lifted Gauss orbit.
  Values identifies the positive constants at the two ends of the curves.
  Pack to Field implement arithmetic for the curve identities. The argument
  of each coefficient list is the reciprocal of the distance above 9 or 4.
  Coefficients are in ascending order. No computed equality is trusted.

The positive variable z in the series part is minus the ratio T/c.
The stored curve K is minus the multiplier of the ordinary t derivative
divided by t. The variable t in this file is shifted by 9 or 4.
-/

/- Gauss -/
namespace Sun369
open Finset Filter Set
open scoped Topology
noncomputable section
def hCoeff : ℕ → ℝ
  | 0 => 1
  | k+1 => (4*(k : ℝ)+1)*(4*k+3)*hCoeff k/(16*(k+1:ℝ)^2)
def H (x : ℝ) : ℝ := ∑' k : ℕ, hCoeff k * x^k

def Hprime (x : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ)+1) * hCoeff (k+1) * x^k

def Hsecond (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ)+2) * ((k : ℝ)+1) * hCoeff (k+2) * x^k

lemma hCoeff_zero : hCoeff 0 = 1 := rfl

lemma hCoeff_nonneg (k : ℕ) : 0 ≤ hCoeff k := by
  induction k with
  | zero => simp [hCoeff]
  | succ k ih => rw [hCoeff]; positivity
lemma hCoeff_step (k : ℕ) :
    16*((k : ℝ)+1)^2*hCoeff (k+1) =
      (4*(k : ℝ)+1)*(4*(k : ℝ)+3)*hCoeff k := by
  rw [hCoeff]
  field_simp
lemma hCoeff_succ_le (k : ℕ) : hCoeff (k+1) ≤ hCoeff k := by
  have hs := hCoeff_step k
  have hk : (0 : ℝ) ≤ k := by positivity
  have hd : 0 ≤ 16*((k : ℝ)+1)^2 - (4*(k : ℝ)+1)*(4*(k : ℝ)+3) := by
    nlinarith
  have hp := mul_nonneg hd (hCoeff_nonneg k)
  by_contra! h
  have hpos : 0 < 16*((k : ℝ)+1)^2 := by positivity
  have hh := mul_pos hpos (sub_pos.mpr h)
  nlinarith only [hs,hp,hh]

lemma hCoeff_le_one (k : ℕ) : hCoeff k ≤ 1 := by
  induction k with
  | zero => simp [hCoeff_zero]
  | succ k ih => exact (hCoeff_succ_le k).trans ih

end
end Sun369
namespace Sun369

open Set
noncomputable section

lemma summable_quad_geom {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+2)^2*r^n) := by
  have h0 := summable_geometric_of_norm_lt_one hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hs : Summable (fun n : ℕ => (n : ℝ)^2*r^n +
      (4*((n : ℝ)^1*r^n) + 4*r^n)) :=
    h2.add ((h1.mul_left (4 : ℝ)).add (h0.mul_left (4 : ℝ)))
  rw [show (fun n : ℕ => ((n : ℝ)+2)^2*r^n) =
      (fun n : ℕ => (n : ℝ)^2*r^n +
        (4*((n : ℝ)^1*r^n) + 4*r^n)) from by
    funext n
    ring]
  exact hs

lemma summable_bounded_series (b : ℕ → ℝ)
    (hb : ∀ n, ‖b n‖ ≤ ((n : ℝ)+2)^2) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => b n*x^n) := by
  have hr : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hx
  refine (summable_quad_geom hr).of_norm_bounded ?_
  intro n
  rw [norm_mul, norm_pow, Real.norm_eq_abs x]
  exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (abs_nonneg x) _)

lemma hCoeff_norm_le (n : ℕ) : ‖hCoeff n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hCoeff_nonneg n)]
  exact hCoeff_le_one n

lemma hprimeCoeff_norm_le (n : ℕ) :
    ‖((n : ℝ)+1)*hCoeff (n+1)‖ ≤ (n : ℝ)+1 := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  simpa using mul_le_mul_of_nonneg_left (hCoeff_norm_le (n+1)) (by positivity : 0 ≤ (n : ℝ)+1)

lemma hsecondCoeff_norm_le (n : ℕ) :
    ‖((n : ℝ)+2)*((n : ℝ)+1)*hCoeff (n+2)‖ ≤ ((n : ℝ)+2)^2 := by
  rw [norm_mul, norm_mul, Real.norm_eq_abs ((n : ℝ)+2), Real.norm_eq_abs ((n : ℝ)+1),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+2),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  calc
    _ ≤ ((n : ℝ)+2)*((n : ℝ)+1)*1 :=
      mul_le_mul_of_nonneg_left (hCoeff_norm_le (n+2)) (by positivity)
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma H_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => hCoeff n*x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  exact (hCoeff_norm_le n).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma Hprime_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)*hCoeff (n+1)*x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  exact (hprimeCoeff_norm_le n).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma Hsecond_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+2)*((n : ℝ)+1)*hCoeff (n+2)*x^n) :=
  summable_bounded_series _ hsecondCoeff_norm_le hx

lemma H_zero : H 0 = 1 := by
  unfold H
  rw [(H_summable (x := 0) (by norm_num)).tsum_eq_zero_add]
  simp [hCoeff_zero]

lemma H_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ H x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  unfold H
  rw [(H_summable hx).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, hCoeff_zero]
  exact le_add_of_nonneg_right (tsum_nonneg (fun n => mul_nonneg (hCoeff_nonneg _) (pow_nonneg hx0 _)))

/-- Uniform differentiation on a smaller open interval; shift the constant term
first, avoiding the exceptional derivative of x^0. -/
lemma series_hasDerivAt (b : ℕ → ℝ) (hb : ∀ n, ‖b n‖ ≤ (n : ℝ)+1)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => ∑' n : ℕ, b n*y^n)
      (∑' n : ℕ, ((n : ℝ)+1)*b (n+1)*x^n) x := by
  let r : ℝ := (|x|+1)/2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hmem : x ∈ Ioo (-r) r := abs_lt.mp hxr
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr0⟩
  have hmajor := summable_quad_geom (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ => b (n+1)*z^(n+1))
        (((n : ℝ)+1)*b (n+1)*y^n) y := by
    intro n y _
    simpa [Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_pow (n+1) y).const_mul (b (n+1))
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖((n : ℝ)+1)*b (n+1)*y^n‖ ≤ ((n : ℝ)+2)^2*r^n := by
    intro n y hy
    have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    have hb' := hb (n+1)
    push_cast at hb'
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs ((n : ℝ)+1),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.norm_eq_abs y]
    have hprod : ((n : ℝ)+1)*‖b (n+1)‖ ≤ ((n : ℝ)+2)^2 := by
      calc
        _ ≤ ((n : ℝ)+1)*((n : ℝ)+1+1) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul hprod (pow_le_pow_left₀ (abs_nonneg y) hy' _) (by positivity) (by positivity)
  have hs0 : Summable (fun n : ℕ => b (n+1)*(0 : ℝ)^(n+1)) := by simp
  have htail := hasDerivAt_tsum_of_isPreconnected hmajor isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected hd hbound hzero hs0 hmem
  have hfull := htail.const_add (b 0)
  apply hfull.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
  have hy1 : |y| < 1 := (abs_lt.mpr hy).trans hr1
  have hs := summable_bounded_series b (fun n => (hb n).trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) hy1
  rw [hs.tsum_eq_zero_add]
  simp

lemma H_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt H (Hprime x) x := by
  unfold H Hprime
  exact series_hasDerivAt hCoeff (fun n => (hCoeff_norm_le n).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) n])) hx

lemma Hprime_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt Hprime (Hsecond x) x := by
  unfold Hprime Hsecond
  convert series_hasDerivAt (fun n => ((n : ℝ)+1)*hCoeff (n+1)) hprimeCoeff_norm_le hx using 1
  apply tsum_congr
  intro n
  push_cast; ring

end
end Sun369
namespace Sun369

noncomputable section

lemma weighted_series_summable (q : ℕ → ℝ) (j : ℕ)
    (hq0 : ∀ n, 0 ≤ q n) (hq : ∀ n, q n ≤ ((n : ℝ)+2)^2)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => q n * hCoeff (n+j) * x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 n) (hCoeff_nonneg _))]
  calc
    _ ≤ q n * 1 := mul_le_mul_of_nonneg_left (hCoeff_le_one _) (hq0 n)
    _ ≤ _ := by simpa using hq n

lemma tsum_shift_mul (b : ℕ → ℝ) (x : ℝ)
    (hs : Summable (fun n : ℕ => b n * x^n)) :
    (∑' n : ℕ, b n * x^n) = b 0 + x*(∑' n : ℕ, b (n+1)*x^n) := by
  calc
    _ = b 0 + ∑' n : ℕ, b (n+1)*x^(n+1) := by
      rw [hs.tsum_eq_zero_add]; simp
    _ = b 0 + ∑' n : ℕ, x*(b (n+1)*x^n) := by
      congr 1
      apply tsum_congr
      intro n
      rw [pow_succ]
      ring
    _ = _ := by rw [tsum_mul_left]

/-- The shifted first moment of the derivative coefficients. -/
lemma Hprime_add_xHsecond_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Hprime x + x*Hsecond x = ∑' n : ℕ, ((n : ℝ)+1)^2*hCoeff (n+1)*x^n := by
  have hs : Summable (fun n : ℕ => (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) :=
    weighted_series_summable (fun n => (n : ℝ)*((n : ℝ)+1)) 1
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)) x hs
  have ht' : (∑' n : ℕ, (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) = x*Hsecond x := by
    simpa [Hsecond, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num,
      mul_comm, mul_left_comm, mul_assoc] using ht
  calc
    _ = (∑' n : ℕ, ((n : ℝ)+1)*hCoeff (n+1)*x^n) +
        (∑' n : ℕ, (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) := by
      rw [ht']; rfl
    _ = ∑' n : ℕ, (((n : ℝ)+1)*hCoeff (n+1)*x^n +
        (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) :=
      ((Hprime_summable hx).tsum_add hs).symm
    _ = _ := by
      apply tsum_congr
      intro n
      ring

lemma H_first_moment {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (n : ℝ)*hCoeff n*x^n) = x*Hprime x := by
  have hs := weighted_series_summable (fun n => (n : ℝ)) 0
    (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)*hCoeff n) x (by simpa using hs)
  simpa [Hprime, Nat.cast_add] using ht

lemma H_second_moment {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (n : ℝ)^2*hCoeff n*x^n) = x*(Hprime x+x*Hsecond x) := by
  have hs := weighted_series_summable (fun n => (n : ℝ)^2) 0
    (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)^2*hCoeff n) x (by simpa using hs)
  rw [Hprime_add_xHsecond_eq_tsum hx]
  simpa [Nat.cast_add] using ht

/-- The real hypergeometric ODE, with denominators cleared by 16. -/
theorem H_ode {x : ℝ} (hx : |x| < 1) :
    16*x*(1-x)*Hsecond x + 16*(1-2*x)*Hprime x - 3*H x = 0 := by
  have hD : Summable (fun n : ℕ => (n : ℝ)*hCoeff n*x^n) := by
    simpa using weighted_series_summable (fun n => (n : ℝ)) 0
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have hQ : Summable (fun n : ℕ => (n : ℝ)^2*hCoeff n*x^n) := by
    simpa using weighted_series_summable (fun n => (n : ℝ)^2) 0
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have hrec : 16*(Hprime x+x*Hsecond x) =
      16*(∑' n : ℕ, (n : ℝ)^2*hCoeff n*x^n) +
      16*(∑' n : ℕ, (n : ℝ)*hCoeff n*x^n) + 3*H x := by
    calc
      _ = ∑' n : ℕ, 16*(((n : ℝ)+1)^2*hCoeff (n+1)*x^n) := by
        rw [Hprime_add_xHsecond_eq_tsum hx, tsum_mul_left]
      _ = ∑' n : ℕ, ((16*((n : ℝ)^2*hCoeff n*x^n) +
          16*((n : ℝ)*hCoeff n*x^n)) + 3*(hCoeff n*x^n)) := by
        apply tsum_congr
        intro n
        calc
          _ = (16*((n : ℝ)+1)^2*hCoeff (n+1))*x^n := by ring
          _ = _ := by rw [hCoeff_step]; ring
      _ = _ := by
        rw [((hQ.mul_left 16).add (hD.mul_left 16)).tsum_add ((H_summable hx).mul_left 3),
          (hQ.mul_left 16).tsum_add (hD.mul_left 16)]
        simp only [tsum_mul_left, H]
  rw [H_first_moment hx, H_second_moment hx] at hrec
  nlinarith only [hrec]

lemma H_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt H x :=
  (H_hasDerivAt hx).continuousAt

lemma Hprime_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt Hprime x :=
  (Hprime_hasDerivAt hx).continuousAt

lemma Hprime_zero : Hprime 0 = 3/16 := by
  have h := hCoeff_step 0
  norm_num [hCoeff_zero] at h
  have h1 : hCoeff 1 = 3/16 := by linarith
  unfold Hprime
  rw [(Hprime_summable (x := 0) (by norm_num)).tsum_eq_zero_add]
  simp [h1]

end
end Sun369
namespace Sun369

open Set
noncomputable section

lemma interval_const_of_zero {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x : ℝ} (hx : x ∈ Icc a b) : f x = f a := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · have hc' : ContinuousOn f (Icc a x) := hc.mono (fun y hy =>
        ⟨hy.1, hy.2.trans hx.2⟩)
    have hd' : ∀ y ∈ Ioo a x, HasDerivAt f ((fun _ : ℝ => (0 : ℝ)) y) y :=
      fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩
    obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc' hd'
    have hz : (f x - f a) / (x-a) = 0 := hy.symm
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr (ne_of_gt h)))

def complementaryInvariant (x : ℝ) : ℝ :=
  x*(1-x)*(H x*Hprime (1-x) + Hprime x*H (1-x))

lemma complementary_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt complementaryInvariant 0 x := by
  have hx' : |x| < 1 := by rw [abs_lt]; exact ⟨by linarith [hx.1], hx.2⟩
  have hy' : |1-x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
  have hi : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun t : ℝ => 1-t) ((0 : ℝ)-1) x at h
    rw [zero_sub] at h
    exact h
  have hy := (H_hasDerivAt hy').comp x hi
  have hy1 := (Hprime_hasDerivAt hy').comp x hi
  have hI := (hasDerivAt_id x).mul hi
  have hd := hI.mul (((H_hasDerivAt hx').mul hy1).add ((Hprime_hasDerivAt hx').mul hy))
  have hox := H_ode hx'
  have hoy := H_ode hy'
  have hz : (1*(1-x)+x*(-1))*(H x*Hprime (1-x)+Hprime x*H (1-x)) +
      x*(1-x)*(Hprime x*Hprime (1-x)+H x*(Hsecond (1-x)*(-1)) +
        (Hsecond x*H (1-x)+Hprime x*(Hprime (1-x)*(-1)))) = 0 := by
    linear_combination (H (1-x)*hox - H x*hoy)/16
  -- `id` is definitionally the identity; expose the derivative value.
  change HasDerivAt complementaryInvariant
    ((1*(1-x)+x*(-1))*(H x*Hprime (1-x)+Hprime x*H (1-x)) +
      x*(1-x)*(Hprime x*Hprime (1-x)+H x*(Hsecond (1-x)*(-1)) +
        (Hsecond x*H (1-x)+Hprime x*(Hprime (1-x)*(-1))))) x at hd
  rw [hz] at hd
  exact hd

lemma complementary_constant {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    complementaryInvariant b = complementaryInvariant a := by
  have hc : ContinuousOn complementaryInvariant (Icc a b) := by
    intro x hx
    have h : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    exact (complementary_hasDerivAt h).continuousAt.continuousWithinAt
  exact interval_const_of_zero hc (fun x hx => complementary_hasDerivAt
    ⟨ha.trans hx.1, hx.2.trans hb⟩) ⟨hab, le_rfl⟩

end
end Sun369
namespace Sun369

open Filter
open scoped Topology
noncomputable section

open Finset
lemma hprod (n : ℕ) :
    ((n:ℝ)+1)*hCoeff (n+1) =
      (1 - 1/4/((n:ℝ)+1))/4 * ∏ j ∈ range n, (1 - (1/4:ℝ)^2/((j:ℝ)+1)^2) := by
  induction n with
  | zero => norm_num [hCoeff]
  | succ n ih =>
    rw [prod_range_succ, hCoeff]
    push_cast
    have hn : 0 < (n:ℝ)+1 := by positivity
    field_simp at ih ⊢
    linear_combination (16*(4*(n:ℝ)+5)*(4*n+7))*ih

lemma hCoeff_weighted_limit :
    Tendsto (fun n : ℕ => (n : ℝ)*hCoeff n) atTop (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have a := (Real.tendsto_euler_sin_prod (1/4)).div_const (Real.pi*(1/4))
  have b := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    (tendsto_const_nhds (x := (1/4:ℝ)) |>.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have e := (b.div_const 4).mul a
  rw [show Real.pi * (1/4) = Real.pi/4 by ring, Real.sin_pi_div_four] at e
  convert e using 1
  · ext n
    push_cast
    rw [hprod]
    field_simp [Real.pi_ne_zero]
  · field_simp [Real.pi_ne_zero]
    ring_nf
lemma hCoeff_limit_zero : Tendsto hCoeff atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h := hCoeff_weighted_limit.mul hInv
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (n : ℝ)*hCoeff n*(n : ℝ)⁻¹ = hCoeff n
  field_simp [hn']

end
end Sun369
namespace Sun369

open Filter Set Finset
open scoped Topology BigOperators
noncomputable section

lemma difference_partial_sum (b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (b (k+1)-b k)) = b n-b 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma eventually_left_interval :
    ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Ioo (1/2 : ℝ) 1 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Iio (1 : ℝ) :=
    self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Ioi (1/2 : ℝ) :=
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      (Ioi_mem_nhds (by norm_num))
  filter_upwards [h1,h2] with x hx hy
  exact ⟨hy,hx⟩

/-- The Abel mean of a convergent coefficient sequence has the same limit.
Both summability hypotheses concern only interior points. -/
lemma abel_mean {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b atTop (𝓝 l))
    (hs : ∀ {x : ℝ}, |x| < 1 → Summable (fun n : ℕ => b n*x^n))
    (ht : ∀ {x : ℝ}, |x| < 1 → Summable (fun n : ℕ => b (n+1)*x^n)) :
    Tendsto (fun x : ℝ => (1-x)*(∑' n : ℕ, b n*x^n))
      (𝓝[<] (1 : ℝ)) (𝓝 l) := by
  have hd : Tendsto (fun n : ℕ => ∑ k ∈ range n, (b (k+1)-b k))
      atTop (𝓝 (l-b 0)) := by
    apply (hb.sub tendsto_const_nhds).congr'
    exact Eventually.of_forall (fun n => (difference_partial_sum b n).symm)
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
  have hxlim : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hxlim.mul ha).const_add (b 0)
  have hc : b 0+1*(l-b 0) = l := by ring
  rw [hc] at hlim
  apply hlim.congr'
  filter_upwards [eventually_left_interval] with x hx
  have hx' : |x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
  have hsum : (∑' n : ℕ, (b (n+1)-b n)*x^n) =
      (∑' n : ℕ, b (n+1)*x^n) - (∑' n : ℕ, b n*x^n) := by
    calc
      _ = ∑' n : ℕ, (b (n+1)*x^n-b n*x^n) := by
        apply tsum_congr
        intro n
        ring
      _ = _ := (ht hx').tsum_sub (hs hx')
  have hshift := tsum_shift_mul b x (hs hx')
  change b 0+x*(∑' n : ℕ, (b (n+1)-b n)*x^n) =
    (1-x)*(∑' n : ℕ, b n*x^n)
  rw [hsum]
  linear_combination -hshift

lemma H_abel_limit : Tendsto (fun x : ℝ => (1-x)*H x)
    (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  unfold H
  apply abel_mean hCoeff_limit_zero (fun hx => H_summable hx)
  intro x hx
  have ht := weighted_series_summable (fun _ => 1) 1
    (fun _ => by norm_num) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  simpa using ht

lemma Hprime_abel_limit : Tendsto (fun x : ℝ => (1-x)*Hprime x)
    (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  have hb : Tendsto (fun n : ℕ => ((n : ℝ)+1)*hCoeff (n+1)) atTop
      (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
    simpa [Function.comp_def, Nat.cast_add] using
      hCoeff_weighted_limit.comp (tendsto_add_atTop_nat 1)
  unfold Hprime
  apply abel_mean hb (fun hx => Hprime_summable hx)
  intro x hx
  have ht := weighted_series_summable (fun n => (n : ℝ)+2) 2
    (fun _ => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  apply ht.congr
  intro n
  push_cast; ring

lemma complementary_limit : Tendsto complementaryInvariant
    (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds
  have hy : Tendsto (fun x : ℝ => 1-x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hone.sub hx
  have h0 : Tendsto (fun x : ℝ => H (1-x)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := (H_continuousAt (x := 0) (by norm_num)).tendsto.comp hy
    simpa [Function.comp_def,H_zero] using h
  have h1 : Tendsto (fun x : ℝ => Hprime (1-x)) (𝓝[<] (1 : ℝ))
      (𝓝 (3/16 : ℝ)) := by
    have h := (Hprime_continuousAt (x := 0) (by norm_num)).tendsto.comp hy
    simpa [Function.comp_def,Hprime_zero] using h
  have hl := hx.mul ((h1.mul H_abel_limit).add (h0.mul Hprime_abel_limit))
  have hl' : (1 : ℝ)*(3/16*0+1*(Real.sqrt 2/(2*Real.pi))) =
      Real.sqrt 2/(2*Real.pi) := by ring
  rw [hl'] at hl
  apply hl.congr'
  exact Eventually.of_forall (fun x => by dsimp [complementaryInvariant]; ring)

lemma h1_midpoint_normalization : H (1/2)*Hprime (1/2) = Real.sqrt 2/Real.pi := by
  have hc : Tendsto complementaryInvariant (𝓝[<] (1 : ℝ))
      (𝓝 (complementaryInvariant (1/2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_left_interval] with x hx
    exact (complementary_constant (by norm_num : (0 : ℝ) < 1/2) hx.1.le hx.2).symm
  have he := tendsto_nhds_unique hc complementary_limit
  calc
    _ = 2*complementaryInvariant (1/2) := by
      unfold complementaryInvariant
      rw [show (1 : ℝ)-1/2 = 1/2 by norm_num]
      ring
    _ = 2*(Real.sqrt 2/(2*Real.pi)) := by rw [he]
    _ = _ := by field_simp [Real.pi_ne_zero]

end
end Sun369

/- Flow -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

lemma flat {x l : ℝ} {f : ℝ → ℝ} (hd : ∀ t ≥ x, HasDerivAt f 0 t)
    (hl : Tendsto f atTop (𝓝 l)) : f x = l := by
  have ht : Tendsto f atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x] with z hz
    exact (interval_const_of_zero (b := z)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => hd t ht.1.le) ⟨hz,le_rfl⟩).symm
  exact tendsto_nhds_unique ht hl

structure Orbit (W V y v : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < y x
  dy : HasDerivAt y (v x / W x) x
  dv : HasDerivAt v (V x * y x / W x) x

structure Square (W V f p q : ℝ → ℝ) (x : ℝ) : Prop where
  df : HasDerivAt f (p x / W x) x
  dp : HasDerivAt p ((q x + 2*V x*f x) / W x) x
  dq : HasDerivAt q (2*V x*p x / W x) x

variable {W V f p q y v : ℝ → ℝ} {a : ℝ}

theorem uniqueness
    (hw : ∀ x ≥ a, 0 < W x) (hs : ∀ x ≥ a, Square W V f p q x)
    (ho : ∀ x ≥ a, Orbit W V y v x)
    (hf : Tendsto f atTop (𝓝 1)) (hp : Tendsto p atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 1))
    (hv : Tendsto v atTop (𝓝 0)) :
    f a = y a ^ 2 ∧ p a = 2*y a*v a := by
  have hI : ∀ x ≥ a, q x * y x ^ 2 - 2*p x*y x*v x + 2*f x*v x^2 = 0 := by
    intro x hx
    apply flat (f := fun t => q t * y t ^ 2 - 2*p t*y t*v t + 2*f t*v t^2)
    · intro t ht
      have s := hs t (hx.trans ht)
      have o := ho t (hx.trans ht)
      convert! ((s.dq.mul (o.dy.pow 2)).sub (((s.dp.const_mul 2).mul o.dy).mul o.dv)).add
        ((s.df.const_mul 2).mul (o.dv.pow 2)) using 1
      simp only [Pi.pow_apply,Pi.mul_apply]
      ring
    · simpa using! ((hq.mul (hy.pow 2)).sub (((hp.const_mul 2).mul hy).mul hv)).add
        ((hf.const_mul 2).mul (hv.pow 2))
  have hJ : ∀ x ≥ a, p x - 2*f x*v x/y x = 0 := by
    intro x hx
    apply flat (f := fun t => p t - 2*f t*v t/y t)
    · intro t ht
      have ha := hx.trans ht
      have s := hs t ha
      have o := ho t ha
      convert! s.dp.sub ((((s.df.const_mul 2).mul o.dv)).div o.dy o.pos.ne') using 1
      simp only [Pi.mul_apply]
      field_simp [o.pos.ne', (hw t ha).ne']
      linear_combination -(hI t ha)
    · simpa using! hp.sub (((hf.const_mul 2).mul hv).div hy one_ne_zero)
  have hK : f a / y a ^ 2 = 1 := by
    apply flat (f := fun t => f t / y t ^ 2)
    · intro t ht
      have s := hs t ht
      have o := ho t ht
      have h := sub_eq_zero.mp (hJ t ht)
      convert! s.df.div (o.dy.pow 2) (pow_ne_zero 2 o.pos.ne') using 1
      simp only [Pi.pow_apply]
      rw [h]
      field_simp [o.pos.ne',(hw t ht).ne']
      ring
    · simpa using! hf.div (hy.pow 2) (by norm_num)
  have e := (div_eq_iff (pow_ne_zero 2 (ho a le_rfl).pos.ne')).mp hK
  rw [one_mul] at e
  refine ⟨e, ?_⟩
  rw [sub_eq_zero.mp (hJ a le_rfl),e]
  field_simp [(ho a le_rfl).pos.ne']

theorem normal_zero {n i : ℝ → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hn : Tendsto n atTop (𝓝 0)) (hi : Tendsto i atTop (𝓝 l))
    (h : ∀ x ≥ a, i x ≠ 0 ∧ ∃ d e, HasDerivAt n d x ∧ HasDerivAt i e x ∧
      2*d*i x = n x*e) : n a = 0 := by
  have hz : n a ^ 2 / i a = 0 := by
    apply flat (f := fun t => n t ^ 2 / i t)
    · intro t ht
      obtain ⟨ne,d,e,hd,he,eq⟩ := h t ht
      convert! (hd.pow 2).div he ne using 1
      simp only [Pi.pow_apply]
      rw [eq_div_iff (pow_ne_zero _ ne)]
      linear_combination -n t * eq
    · simpa using! (hn.pow 2).div hi hl
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz).resolve_right (h a le_rfl).1)


def liftY (r u y : ℝ → ℝ) (x : ℝ) := r x * y (u x)
def liftV (r u k b y v : ℝ → ℝ) (x : ℝ) :=
  b x * liftY r u y x + r x * k x * v (u x)

structure Gauge (R U W V u r k b : ℝ → ℝ) (x : ℝ) : Prop where
  src : R (u x) ≠ 0
  dst : W x ≠ 0
  pos : 0 < r x
  du : HasDerivAt u (k x * R (u x) / W x) x
  dr : HasDerivAt r (b x * r x / W x) x
  dk : HasDerivAt k (-2*b x*k x / W x) x
  db : HasDerivAt b ((V x - b x^2 - k x^2 * U (u x)) / W x) x

theorem Gauge.apply {R U u r k b : ℝ → ℝ} {x : ℝ}
    (g : Gauge R U W V u r k b x) (o : Orbit R U y v (u x)) :
    Orbit W V (liftY r u y) (liftV r u k b y v) x := by
  have dy : HasDerivAt (liftY r u y) (liftV r u k b y v x / W x) x := by
    convert! g.dr.mul (o.dy.comp x g.du) using 1
    simp only [Function.comp_apply,liftV,liftY]
    field_simp [g.src,g.dst]
  refine ⟨mul_pos g.pos o.pos,dy,?_⟩
  convert! (g.db.mul dy).add ((g.dr.mul g.dk).mul (o.dv.comp x g.du)) using 1
  simp only [Function.comp_apply,Pi.mul_apply,liftV,liftY]
  field_simp [g.src,g.dst]
  ring

def flux (x : ℝ) := x*(1-x)*Hprime x
def baseR (x : ℝ) := x*(1-x)
def baseU (x : ℝ) := 3/16 * baseR x

lemma fluxD {x : ℝ} (h : |x| < 1) : HasDerivAt flux (3/16*H x) x := by
  have u := hasDerivAt_id' x
  have t := (u.mul ((hasDerivAt_const x (1:ℝ)).sub u)).mul (Hprime_hasDerivAt h)
  convert! t using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination -1/16 * H_ode h

theorem baseOrbit {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    Orbit baseR baseU H flux x := by
  have ha : |x| < 1 := by rw [abs_of_pos h.1]; exact h.2
  have hp := mul_pos h.1 (sub_pos.mpr h.2)
  refine ⟨lt_of_lt_of_le zero_lt_one (H_ge_one h.1.le h.2), ?_, ?_⟩
  · unfold flux baseR
    rw [mul_div_cancel_left₀ _ hp.ne']
    exact H_hasDerivAt ha
  · unfold baseU baseR
    convert fluxD ha using 1
    field_simp [hp.ne',h.1.ne',(sub_pos.mpr h.2).ne']

theorem gaussPair {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    H x * flux (1-x) + flux x * H (1-x) = Real.sqrt 2 / (2*Real.pi) := by
  have hc : Tendsto complementaryInvariant (𝓝[<] (1 : ℝ))
      (𝓝 (complementaryInvariant x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.2),self_mem_nhdsWithin]
      with t ht ht'
    exact (complementary_constant h.1 (le_of_lt ht) ht').symm
  rw [← tendsto_nhds_unique hc complementary_limit]
  unfold complementaryInvariant flux
  ring
end
end Sun369

/- Charts -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

def scaleG (k : ℝ → ℝ) (w : ℝ) := Real.sqrt (k 1 / k w)
def GY (u k : ℝ → ℝ) := liftY (scaleG k) u H
def GV (u k b : ℝ → ℝ) := liftV (scaleG k) u k b H flux

structure Chart (R U u k b : ℝ → ℝ) : Prop where
  nz : ∀ x ∈ Ico (0:ℝ) 1, R x ≠ 0
  neg : ∀ x ∈ Icc (0:ℝ) 1, k x < 0
  arg : ∀ x ∈ Ico (0:ℝ) 1, u x ∈ Ioo (0:ℝ) 1
  du : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt u (k x * baseR (u x) / R x) x
  dk : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt k (-2*b x*k x / R x) x
  db : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt b ((U x - b x^2 - k x^2 * baseU (u x)) / R x) x
  cu : ContinuousAt u 1
  ck : ContinuousAt k 1
  cb : ContinuousAt b 1
  u1 : u 1 = 0
  b1 : b 1 = 0

variable {R U u k b : ℝ → ℝ}
theorem Chart.orbit (c : Chart R U u k b) {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) :
    Orbit R U (GY u k) (GV u k b) x := by
  have hx := c.arg x h
  have kn := c.neg x ⟨h.1,h.2.le⟩
  have kl := c.neg 1 ⟨zero_le_one,le_rfl⟩
  have kp := div_pos_of_neg_of_neg kl kn
  have sp := Real.sqrt_pos.mpr kp
  apply Gauge.apply _ (baseOrbit hx)
  refine ⟨(mul_pos hx.1 (sub_pos.mpr hx.2)).ne',c.nz x h,sp,c.du x h,?_,c.dk x h,c.db x h⟩
  convert! (((hasDerivAt_const x (k 1)).div (c.dk x h) kn.ne).sqrt kp.ne') using 1
  simp only [Pi.div_apply,scaleG]
  field_simp [c.nz x h,kn.ne,sp.ne']
  rw [Real.sq_sqrt kp.le]
  field_simp [kn.ne]
  ring

theorem Chart.limits (c : Chart R U u k b) {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 1)) :
    Tendsto (fun t => GY u k (w t)) atTop (𝓝 1) ∧
    Tendsto (fun t => GV u k b (w t)) atTop (𝓝 0) := by
  have kn := c.neg 1 ⟨zero_le_one,le_rfl⟩
  have hu : Tendsto (fun t => u (w t)) atTop (𝓝 0) := c.u1 ▸ c.cu.tendsto.comp hw
  have hb : Tendsto (fun t => b (w t)) atTop (𝓝 0) := c.b1 ▸ c.cb.tendsto.comp hw
  have hk : Tendsto (fun t => k (w t)) atTop (𝓝 (k 1)) := c.ck.tendsto.comp hw
  have hs : Tendsto (fun t => scaleG k (w t)) atTop (𝓝 1) := by
    simpa [div_self kn.ne] using! ((tendsto_const_nhds (x := k 1)).div hk kn.ne).sqrt
  have hy : Tendsto (fun t => GY u k (w t)) atTop (𝓝 1) := by
    simpa [H_zero] using! hs.mul ((H_continuousAt (x := 0) (by norm_num)).tendsto.comp hu)
  have hp := (fluxD (x := 0) (by norm_num)).continuousAt.tendsto.comp hu
  refine ⟨hy,?_⟩
  simpa [flux] using! (hb.mul hy).add ((hs.mul hk).mul hp)

theorem pairAtZero {u' k' b' : ℝ → ℝ} (c : Chart R U u k b)
    (cu : u' 0 = 1-u 0) (ck : k' 0 = k 0) (cb : b' 0 = -b 0)
    {d : ℝ} (he : Real.sqrt (k 1/k 0) * Real.sqrt (k' 1/k 0) * k 0 * Real.sqrt 2 = -2*d) :
    GY u k 0 * GV u' k' b' 0 + GY u' k' 0 * GV u k b 0 = -d/Real.pi := by
  have h := gaussPair (c.arg 0 ⟨le_rfl,zero_lt_one⟩)
  unfold GY GV liftV liftY scaleG
  rw [cu,ck,cb]
  calc
    _ = Real.sqrt (k 1/k 0) * Real.sqrt (k' 1/k 0) * k 0 *
        (H (u 0)*flux (1-u 0) + flux (u 0)*H (1-u 0)) := by ring
    _ = _ := by rw [h, ← mul_div_assoc,he]; ring

def R₀ (x : ℝ) := 1-x^2
def U₀ (x : ℝ) := 3/16 * R₀ x
def u₀ (x : ℝ) := (1-x)/2
def k₀ (_ : ℝ) : ℝ := -2
def b₀ (_ : ℝ) : ℝ := 0

lemma R₀_pos {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) : 0 < R₀ x := by
  unfold R₀
  nlinarith [h.1,h.2]

theorem chart₀ : Chart R₀ U₀ u₀ k₀ b₀ := by
  refine ⟨fun _ h => (R₀_pos h).ne',fun _ _ => by norm_num [k₀],?_,?_,?_,?_,?_,
    continuousAt_const,continuousAt_const,by norm_num [u₀],rfl⟩
  · intro x h
    unfold u₀
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · intro x h
    convert! (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).div_const 2) using 1
    rw [div_eq_iff (R₀_pos h).ne']
    unfold R₀ k₀ baseR u₀
    ring
  · intro x _
    simpa [b₀,k₀] using! (hasDerivAt_const x (-2:ℝ))
  · intro x h
    convert! hasDerivAt_const x (0:ℝ) using 1
    rw [div_eq_iff (R₀_pos h).ne']
    unfold U₀ R₀ b₀ k₀ baseU baseR u₀
    ring
  · unfold u₀
    fun_prop


def rad (x : ℝ) := Real.sqrt (x^2 + 8)
def den (e x : ℝ) := 2 - e*x
def R₁ (x : ℝ) := R₀ x * rad x / 3
def U₁ (x : ℝ) := R₀ x * (x^2+3)/12
def u₁ (e x : ℝ) := (1 - (5*x - 4*e)*rad x/(3*den e x^2))/2
def k₁ (e x : ℝ) := -2 * den e x
def b₁ (e x : ℝ) := e*R₁ x/(2*den e x)

lemma radPos (x : ℝ) : 0 < rad x := by unfold rad; positivity
lemma radSq (x : ℝ) : rad x ^ 2 = x^2+8 := Real.sq_sqrt (by positivity)
lemma radD (x : ℝ) : HasDerivAt rad (x/rad x) x := by
  convert! (((hasDerivAt_id' x).pow 2).add_const 8).sqrt (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [Pi.pow_apply, rad]
  ring

lemma R₁D (x : ℝ) : HasDerivAt R₁ ((-2*x*rad x+R₀ x*(x/rad x))/3) x := by
  convert! ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).mul
    (radD x)).div_const 3) using 1
  simp only [R₀, Pi.pow_apply, Pi.sub_apply]
  ring

variable {e x : ℝ}
lemma dpos (he : e=1 ∨ e= -1) (hx : x ∈ Icc (0:ℝ) 1) : 0 < den e x := by
  unfold den
  rcases he with rfl|rfl <;> linarith [hx.1,hx.2]
lemma denD (e x : ℝ) : HasDerivAt (den e) (-e) x := by
  convert! (hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_id' x).const_mul e) using 1
  ring

lemma baseProd (he : e=1 ∨ e= -1) (hx : x ∈ Ico (0:ℝ) 1) :
    baseR (u₁ e x) = 4*(1-e*x)*(1+e*x)^3/(9*den e x^4) := by
  have hd := dpos he ⟨hx.1,hx.2.le⟩
  unfold baseR u₁
  field_simp [hd.ne']
  have h := radSq x
  unfold den
  rcases he with rfl|rfl <;> grind only

lemma u₁D (he : e=1 ∨ e= -1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (u₁ e) (k₁ e x * baseR (u₁ e x) / R₁ x) x := by
  have hd := dpos he ⟨hx.1,hx.2.le⟩
  have hr := radPos x
  have ha := R₀_pos hx
  have h := ((((hasDerivAt_id' x).const_mul 5).sub_const (4*e)).mul (radD x)).div
    (((denD e x).pow 2).const_mul 3) (by simp only [Pi.pow_apply]; positivity)
  convert! (((hasDerivAt_const x (1:ℝ)).sub h).div_const 2) using 1
  simp only [Pi.mul_apply,Pi.pow_apply,baseProd he hx,k₁,R₁]
  field_simp [hd.ne',hr.ne',ha.ne']
  have hs := radSq x
  unfold den R₀
  rcases he with rfl|rfl <;> grind only

lemma b₁D (he : e=1 ∨ e= -1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (b₁ e) ((U₁ x - b₁ e x^2 - k₁ e x^2 * baseU (u₁ e x)) / R₁ x) x := by
  have hd := dpos he ⟨hx.1,hx.2.le⟩
  have hr := radPos x
  have ha := R₀_pos hx
  convert! (((R₁D x).const_mul e).div ((denD e x).const_mul 2) (by positivity)) using 1
  simp only [U₁,b₁,k₁,baseU,baseProd he hx,R₁]
  field_simp [hd.ne',hr.ne',ha.ne']
  have hs := radSq x
  unfold den R₀
  rcases he with rfl|rfl <;> grind only


theorem chart₁ (he : e=1 ∨ e= -1) : Chart R₁ U₁ (u₁ e) (k₁ e) (b₁ e) := by
  have hd := dpos he (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hr : ∀ y ∈ Ico (0:ℝ) 1, R₁ y ≠ 0 := by
    intro y hy
    have := R₀_pos hy
    have := radPos y
    unfold R₁
    positivity
  refine ⟨hr,?_,?_,fun _ h => u₁D he h,?_,fun _ h => b₁D he h,?_,?_,?_,?_,?_⟩
  · intro y hy
    unfold k₁
    exact mul_neg_of_neg_of_pos (by norm_num) (dpos he hy)
  · intro y hy
    have hp : 0 < baseR (u₁ e y) := by
      rw [baseProd he hy]
      have a := dpos he ⟨hy.1,hy.2.le⟩
      have b : 0 < 1-e*y := by rcases he with rfl|rfl <;> linarith [hy.1,hy.2]
      have c : 0 < 1+e*y := by rcases he with rfl|rfl <;> linarith [hy.1,hy.2]
      positivity
    unfold baseR at hp
    rcases mul_pos_iff.mp hp with h|h
    · exact ⟨h.1,sub_pos.mp h.2⟩
    · linarith [h.1,h.2]
  · intro y hy
    have a := dpos he ⟨hy.1,hy.2.le⟩
    convert! (denD e y).const_mul (-2) using 1
    unfold b₁ k₁
    field_simp [a.ne',hr y hy]
  · unfold u₁
    have := (radD 1).continuousAt
    have := (denD e 1).continuousAt
    fun_prop (disch := positivity)
  · exact ((denD e 1).const_mul (-2)).continuousAt
  · exact (continuousAt_const.mul (R₁D 1).continuousAt).div
      (continuousAt_const.mul (denD e 1).continuousAt) (by positivity)
  · have rs : rad 1 = 3 := by nlinarith [radSq 1,radPos 1]
    rcases he with rfl|rfl <;> norm_num [u₁,den,rs]
  · norm_num [b₁,R₁,R₀]

structure Model (R U : ℝ → ℝ) (d : ℝ) : Prop where
  pair : ∃ u k b u' k' b', Chart R U u k b ∧ Chart R U u' k' b' ∧
    GY u k 0 * GV u' k' b' 0 + GY u' k' 0 * GV u k b 0 = -d/Real.pi

theorem model₀ : Model R₀ U₀ (Real.sqrt 2) := by
  refine ⟨u₀,k₀,b₀,u₀,k₀,b₀,chart₀,chart₀,
    pairAtZero chart₀ (by norm_num [u₀]) rfl (by norm_num [b₀]) ?_⟩
  norm_num [k₀]

theorem model₁ : Model R₁ U₁ (Real.sqrt 6) := by
  have cp := chart₁ (e := 1) (Or.inl rfl)
  have cm := chart₁ (e := -1) (Or.inr rfl)
  refine ⟨_,_,_,_,_,_,cp,cm,pairAtZero cp
    (by unfold u₁ den; ring) (by norm_num [k₁,den]) (by unfold b₁ den; ring) ?_⟩
  norm_num [k₁,den]
  rw [show (6:ℝ) = 3*2 by norm_num,Real.sqrt_mul (by norm_num : 0 ≤ (3:ℝ))]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end
end Sun369

/- Compare -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

structure Restriction (W V f p q : ℝ → ℝ) (a : ℝ) : Prop where
  pos : ∀ x ≥ a, 0 < W x
  sys : ∀ x ≥ a, Square W V f p q x
  hf : Tendsto f atTop (𝓝 1)
  hp : Tendsto p atTop (𝓝 0)
  hq : Tendsto q atTop (𝓝 0)

structure Pull (R U W V w r k b : ℝ → ℝ) (a : ℝ) : Prop where
  arg : ∀ x ≥ a, w x ∈ Ico (0:ℝ) 1
  eqs : ∀ x ≥ a, Gauge R U W V w r k b x
  hw : Tendsto w atTop (𝓝 1)
  hr : Tendsto r atTop (𝓝 1)
  hk : Tendsto k atTop (𝓝 1)
  hb : Tendsto b atTop (𝓝 0)
  init : w a = 0
  norm : r a^2 * k a = 1

variable {W V f p q R U w r k b : ℝ → ℝ} {a d : ℝ}

lemma compareOne (s : Restriction W V f p q a) (g : Pull R U W V w r k b a)
    {u j l : ℝ → ℝ} (c : Chart R U u j l) :
    f a = (r a * GY u j 0)^2 ∧
    p a = 2*(r a * GY u j 0)*(b a*(r a * GY u j 0) + r a*k a*GV u j l 0) := by
  have o := fun t ht => (g.eqs t ht).apply (c.orbit (g.arg t ht))
  obtain ⟨hy,hv⟩ := c.limits g.hw
  have h := uniqueness s.pos s.sys o s.hf s.hp s.hq
    (by simpa using! g.hr.mul hy)
    (by simpa using! (g.hb.mul (g.hr.mul hy)).add ((g.hr.mul g.hk).mul hv))
  simpa only [liftY,liftV,g.init] using h

lemma mixSquares {x y v z B K F P : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : F = x^2 ∧ P = 2*x*(B*x+K*v))
    (e' : F = y^2 ∧ P = 2*y*(B*y+K*z)) :
    P = 2*B*F + K*(x*z+y*v) := by
  have h : x = y := by nlinarith [e.1,e'.1]
  subst y
  rw [e.1]
  linear_combination e.2/2 + e'.2/2

theorem weighted (s : Restriction W V f p q a) (g : Pull R U W V w r k b a)
    (m : Model R U d) (L M : ℝ) (hc : L * W a + 2*M*b a = 0) :
    L*f a + M*(p a/W a) = (-M*d/W a)/Real.pi := by
  obtain ⟨u,j,l,u',j',l',c,c',h⟩ := m.pair
  have pos := (g.eqs a le_rfl).pos
  have e := mixSquares
    (mul_pos pos (c.orbit (x := 0) ⟨le_rfl,zero_lt_one⟩).pos)
    (mul_pos pos (c'.orbit (x := 0) ⟨le_rfl,zero_lt_one⟩).pos)
    (compareOne s g c) (compareOne s g c')
  have hp : p a = 2*b a*f a + -d/Real.pi := by
    rw [e,← h]
    linear_combination (GY u j 0 * GV u' j' l' 0 + GY u' j' 0 * GV u j l 0)*g.norm
  rw [hp]
  field_simp [(s.pos a le_rfl).ne',Real.pi_ne_zero]
  linear_combination f a*Real.pi*hc

def Wgt (B : ℝ → ℝ) (t : ℝ) := Real.sqrt (B t)
def rt (Z : ℝ → ℝ) (t : ℝ) := Real.sqrt (Real.sqrt (Z t))
def speed (Z : ℝ → ℝ) (t : ℝ) := (Real.sqrt (Z t))⁻¹
def drift (B h : ℝ → ℝ) (t : ℝ) := Wgt B t * h t

lemma pullGauge {x : ℝ} {B Z h : ℝ → ℝ} {db dh : ℝ}
    (hB : 0 < B x) (hZ : 0 < Z x) (hR : R (w x) ≠ 0)
    (dB : HasDerivAt B db x) (dZ : HasDerivAt Z (4*h x*Z x) x)
    (dH : HasDerivAt h dh x)
    (dw : HasDerivAt w (speed Z x * R (w x) / Wgt B x) x)
    (eq : B x*(dh+h x^2)+db/2*h x+U (w x)/Z x = V x) :
    Gauge R U (Wgt B) V w (rt Z) (speed Z) (drift B h) x := by
  have hs := Real.sqrt_pos.mpr hZ
  have hr := Real.sqrt_pos.mpr hs
  have hb := Real.sqrt_pos.mpr hB
  have dz := dZ.sqrt hZ.ne'
  refine ⟨hR,hb.ne',hr,dw,?_,?_,?_⟩
  · convert! dz.sqrt hs.ne' using 1
    unfold drift rt Wgt
    field_simp
    rw [Real.sq_sqrt hs.le]
    linear_combination 4*h x*Real.sq_sqrt hZ.le
  · convert! dz.inv hs.ne' using 1
    unfold speed drift Wgt
    field_simp
    rw [Real.sq_sqrt hZ.le]
    ring
  · convert! (dB.sqrt hB.ne').mul dH using 1
    unfold speed drift Wgt
    rw [← eq,mul_pow,Real.sq_sqrt hB.le,inv_pow,Real.sq_sqrt hZ.le]
    field_simp
    linear_combination -2*Z x*dh*Real.sq_sqrt hB.le
end
end Sun369

/- Pack -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Polynomial

lemma split (p : ℕ[X]) (n : ℕ) : p.coeff 0 + n * p.divX.eval n = p.eval n := by
  have h := congrArg (eval n) (divX_mul_X_add p)
  simpa [eval_add,eval_mul,mul_comm,add_comm] using h

lemma unique (b : ℕ) (p q : ℕ[X]) (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (he : p.eval b = q.eval b) : p = q := by
  ext i
  induction i generalizing p q with
  | zero =>
    have a := split p 1
    have c := split q 1
    rw [one_mul] at a c
    have e := congrArg (· % b) he
    rw [← split p b, ← split q b,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show p.coeff 0 < b by omega),
        Nat.mod_eq_of_lt (show q.coeff 0 < b by omega)] at e
    exact e
  | succ i ih =>
    have a := split p 1
    have c := split q 1
    rw [one_mul] at a c
    have e := congrArg (· % b) he
    rw [← split p b, ← split q b,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show p.coeff 0 < b by omega),
        Nat.mod_eq_of_lt (show q.coeff 0 < b by omega)] at e
    rw [← split p b, ← split q b,e] at he
    rw [← coeff_divX,← coeff_divX]
    exact ih _ _ (by omega) (by omega) (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he))

/- Signed polynomial represented by two nonnegative polynomials. The soundness
   proof is never unfolded when checking a particular packed equality. -/
structure P where
  val : ℝ → ℝ
  pos : ℕ → ℕ
  neg : ℕ → ℕ
  sound : ∃ p q : ℕ[X], (∀ n, p.eval n = pos n) ∧ (∀ n, q.eval n = neg n) ∧
    ∀ x : ℝ, val x = aeval x p - aeval x q

namespace P
def num (n : ℕ) : P := ⟨fun _ => n,fun _ => n, fun _ => 0,
  C n, 0, by simp, by simp, by simp⟩
instance (n : ℕ) : OfNat P n := ⟨num n⟩
def v : P := ⟨id,id,fun _ => 0,X,0,by simp,by simp,by simp⟩
def plus (a b : P) : P where
  val x := a.val x + b.val x
  pos n := a.pos n + b.pos n
  neg n := a.neg n + b.neg n
  sound := by
    obtain ⟨p,q,hp,hq,h⟩ := a.sound
    obtain ⟨r,s,hr,hs,e⟩ := b.sound
    exact ⟨p+r,q+s,by simp [hp,hr],by simp [hq,hs],by intro x; rw [h,e,map_add,map_add]; ring⟩
def minus (a : P) : P where
  val x := -a.val x
  pos := a.neg
  neg := a.pos
  sound := by
    obtain ⟨p,q,hp,hq,h⟩ := a.sound
    exact ⟨q,p,hq,hp,by intro x; rw [h]; ring⟩
def times (a b : P) : P where
  val x := a.val x * b.val x
  pos n := a.pos n * b.pos n + a.neg n * b.neg n
  neg n := a.pos n * b.neg n + a.neg n * b.pos n
  sound := by
    obtain ⟨p,q,hp,hq,h⟩ := a.sound
    obtain ⟨r,s,hr,hs,e⟩ := b.sound
    refine ⟨p*r+q*s,p*s+q*r,by simp [hp,hq,hr,hs],by simp [hp,hq,hr,hs],?_⟩
    intro x
    simp only [h,e,map_add,map_mul]
    ring
instance : Add P := ⟨plus⟩
instance : Mul P := ⟨times⟩
instance : Neg P := ⟨minus⟩
instance : Sub P := ⟨fun a b => a + -b⟩

def ok (p : P) : Bool :=
  let b := p.pos 1 + p.neg 1 + 1
  p.pos b == p.neg b

lemma zero {a : P} (h : a.ok = true) (x : ℝ) : a.val x = 0 := by
  obtain ⟨p,q,hp,hq,e⟩ := a.sound
  simp only [ok,beq_iff_eq] at h
  rw [e,unique (a.pos 1 + a.neg 1 + 1) p q (by rw [hp]; omega) (by rw [hq]; omega)
    (by rw [hp,hq]; exact h),sub_self]

lemma eq {a b : P} (h : (a-b).ok = true) (x : ℝ) : a.val x = b.val x :=
  sub_eq_zero.mp (zero h x)

end P
end Cert
end
end Sun369

/- Jet -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Polynomial

def P.positive (a : P) : Bool := a.neg 1 == 0 && 0 < a.pos 0

lemma P.positive_val {a : P} (h : a.positive = true) {x : ℝ} (hx : 0 ≤ x) :
    0 < a.val x := by
  obtain ⟨p,q,hp,hq,e⟩ := a.sound
  simp only [positive,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have q0 : q = 0 := unique 1 q 0 (by rw [hq,h.1]; decide) (by simp) (by simp [hq,h.1])
  have nn : ∀ z : ℕ[X], 0 ≤ aeval x z := by
    intro z
    induction z using Polynomial.induction_on' with
    | add p q hp' hq' => rw [map_add]; exact add_nonneg hp' hq'
    | monomial n k =>
      rw [aeval_def,eval₂_monomial]
      change 0 ≤ (k:ℝ)*x^n
      positivity
  have ep : 0 < p.coeff 0 := by have h0 := split p 0; rw [zero_mul,add_zero,hp] at h0; rw [h0]; exact h.2
  rw [e,q0,map_zero,sub_zero,← divX_mul_X_add p,map_add,map_mul,aeval_X,aeval_C]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (nn _) hx) (by simpa using (Nat.cast_pos (α:=ℝ)).mpr ep)

structure J where
  p : P
  d : P
  hd : ∀ x, HasDerivAt p.val (d.val x) x

namespace J
def num (n : ℕ) : J := ⟨P.num n,0,fun x => by change HasDerivAt _ ((0:ℕ):ℝ) x; rw [Nat.cast_zero]; exact hasDerivAt_const x (n:ℝ)⟩
instance (n : ℕ) : OfNat J n := ⟨num n⟩
def X : J := ⟨P.v,1,fun x => by
  change HasDerivAt id ((1:ℕ):ℝ) x
  rw [Nat.cast_one]
  exact hasDerivAt_id x⟩
instance : Add J := ⟨fun a b => ⟨a.p+b.p,a.d+b.d,fun x => (a.hd x).add (b.hd x)⟩⟩
instance : Neg J := ⟨fun a => ⟨-a.p,-a.d,fun x => (a.hd x).neg⟩⟩
instance : Sub J := ⟨fun a b => a + -b⟩
instance : Mul J := ⟨fun a b => ⟨a.p*b.p,a.d*b.p+a.p*b.d,fun x =>
  (a.hd x).mul (b.hd x)⟩⟩
def pow (a : J) : ℕ → J
  | 0 => 1
  | n+1 => pow a n * a
instance : Pow J ℕ := ⟨pow⟩

def poly : List ℤ → J
  | [] => 0
  | (Int.ofNat n) :: l => num n + X * poly l
  | (Int.negSucc n) :: l => -num (n+1) + X * poly l

def val (a : J) := a.p.val

structure Den where
  j : J
  pos : ∀ {x : ℝ}, 0 ≤ x → 0 < j.val x

def den (a : J) (h : a.p.positive = true) : Den := ⟨a,fun hx => P.positive_val h hx⟩
instance : Mul Den := ⟨fun a b => ⟨a.j*b.j, fun hx => mul_pos (a.pos hx) (b.pos hx)⟩⟩
instance : One Den := ⟨⟨1,fun {_} _ => by change (0:ℝ) < ((1:ℕ):ℝ); norm_num⟩⟩

end J

structure F where
  a : P
  b : P
  c : P
  hc : ∀ {x : ℝ}, 0 ≤ x → 0 < c.val x

namespace F
def val (p : F) (x s : ℝ) := (p.a.val x + p.b.val x * s) / p.c.val x
def ofP (p : P) : F := ⟨p,0,1,fun {_} _ => by change (0:ℝ) < ((1:ℕ):ℝ); norm_num⟩
instance (n : ℕ) : OfNat F n := ⟨ofP (P.num n)⟩
instance : Neg F := ⟨fun a => ⟨-a.a,-a.b,a.c,a.hc⟩⟩
instance : Add F := ⟨fun a b => ⟨a.a*b.c+a.c*b.a,a.b*b.c+a.c*b.b,a.c*b.c,
  fun h => mul_pos (a.hc h) (b.hc h)⟩⟩
instance : Sub F := ⟨fun a b => a + -b⟩
def mul (D : P) (a b : F) : F :=
  ⟨a.a*b.a+D*a.b*b.b,a.a*b.b+a.b*b.a,a.c*b.c,fun h => mul_pos (a.hc h) (b.hc h)⟩
def ok (f : F) : Bool := f.a.ok && f.b.ok

variable {x s : ℝ}
lemma add (a b : F) (hx : 0 ≤ x) :
    (a+b).val x s = a.val x s + b.val x s := by
  change (a.a.val x*b.c.val x+a.c.val x*b.a.val x+
    (a.b.val x*b.c.val x+a.c.val x*b.b.val x)*s)/(a.c.val x*b.c.val x) = _
  unfold val
  field_simp [(a.hc hx).ne',(b.hc hx).ne']
  ring
lemma neg (a : F) : (-a).val x s = -a.val x s := by
  change (-a.a.val x + -a.b.val x*s)/a.c.val x = _
  unfold val
  ring
lemma sub (a b : F) (hx : 0 ≤ x) :
    (a-b).val x s = a.val x s - b.val x s := by
  rw [show a-b = a + -b from rfl,add _ _ hx,neg,sub_eq_add_neg]
lemma prod {D : P} (a b : F) (hs : s^2 = D.val x) :
    (mul D a b).val x s = a.val x s * b.val x s := by
  change (a.a.val x*b.a.val x+D.val x*a.b.val x*b.b.val x+
    (a.a.val x*b.b.val x+a.b.val x*b.a.val x)*s)/(a.c.val x*b.c.val x) = _
  unfold val
  rw [← hs]
  ring
lemma eq {a b : F} (h : (a-b).ok = true) (hx : 0 ≤ x) (s : ℝ) :
    a.val x s = b.val x s := by
  rw [← sub_eq_zero,← sub _ _ hx]
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [val,P.zero u,P.zero v]
  ring
end F
end Cert
end
end Sun369

/- Field -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert

structure Q where
  a : J
  b : J
  c : J.Den

namespace Q
def f (p : Q) : F := ⟨p.a.p,p.b.p,p.c.j.p,p.c.pos⟩
def val (p : Q) (D : J.Den) (x : ℝ) := p.f.val x (Real.sqrt (D.j.val x))
def diff (p : Q) (D : J.Den) : F :=
  let v := D.j.p + D.j.p
  let c := p.c.j
  ⟨v*(p.a.d*c.p-p.a.p*c.d),v*(p.b.d*c.p-p.b.p*c.d)+D.j.d*p.b.p*c.p,
    v*c.p*c.p,fun hx => mul_pos (mul_pos (add_pos (D.pos hx) (D.pos hx))
        (p.c.pos hx)) (p.c.pos hx)⟩

lemma form (p : Q) (D : J.Den) (x : ℝ) :
    p.val D x = (p.a.val x+p.b.val x * Real.sqrt (D.j.val x))/p.c.j.val x := rfl

lemma deriv (p : Q) (D : J.Den) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (p.val D) ((p.diff D).val x (Real.sqrt (D.j.val x))) x := by
  have hd := D.pos hx
  have hc := p.c.pos hx
  have h := Real.sqrt_pos.mpr hd
  have hs : HasDerivAt (fun t => Real.sqrt (D.j.val t))
      (D.j.d.val x * Real.sqrt (D.j.val x)/(D.j.val x + D.j.val x)) x := by
    convert! (D.j.hd x).sqrt hd.ne' using 1
    change _ = D.j.d.val x / (2*Real.sqrt (D.j.val x))
    rw [← two_mul]
    field_simp
    rw [Real.sq_sqrt hd.le]
  convert! ((p.a.hd x).add ((p.b.hd x).mul hs)).div (p.c.j.hd x) hc.ne' using 1
  let c := p.c.j
  let v := D.j.val x + D.j.val x
  change (v*(p.a.d.val x*c.val x-p.a.val x*c.d.val x) +
    (v*(p.b.d.val x*c.val x-p.b.val x*c.d.val x)+D.j.d.val x*p.b.val x*c.val x)*
      Real.sqrt (D.j.val x))/(v*c.val x*c.val x) =
    ((p.a.d.val x+(p.b.d.val x*Real.sqrt (D.j.val x)+p.b.val x*
      (D.j.d.val x * Real.sqrt (D.j.val x)/v)))*c.val x -
      (p.a.val x+p.b.val x*Real.sqrt (D.j.val x))*c.d.val x)/c.val x^2
  have hv : 0 < v := add_pos hd hd
  have hcc : 0 < c.val x := hc
  field_simp
  ring

lemma cont (p : Q) (D : J.Den) : ContinuousAt (p.val D) 0 :=
  (p.deriv D le_rfl).continuousAt

end Q

def quad (a b c : List ℤ) (hc : (J.poly c).p.positive = true) : Q :=
  ⟨J.poly a,J.poly b,J.den (J.poly c) hc⟩

def rat (a c : List ℤ) (hc : (J.poly c).p.positive = true) : Q :=
  quad a [] c hc

structure Data where
  D : J.Den
  B : Q
  V : Q
  H : Q
  Z : Q
  C : Q
  J0 : Q
  m : Q
  U : Q
  S : Q

namespace Data

def idV (p : Data) : Bool :=
  let M := F.mul p.D.j.p
  let x := F.ofP P.v
  let b := p.B.f
  let h := p.H.f
  let z := p.Z.f
  (M z (M 2 (M b (M h h - M x (p.H.diff p.D)) - p.V.f) -
    M x (M (p.B.diff p.D) h)) + M 2 p.U.f).ok

def idZ (p : Data) : Bool :=
  let M := F.mul p.D.j.p
  (M (F.ofP P.v) (p.Z.diff p.D) + M 4 (M p.H.f p.Z.f)).ok

def numW (p : Data) : F :=
  let M := F.mul p.D.j.p
  M p.J0.f (p.C.diff p.D) - M 2 (M (p.J0.diff p.D) p.C.f)

def idS (p : Data) : Bool :=
  let M := F.mul p.D.j.p
  let v := M (F.ofP P.v) p.numW
  let c := p.C.f
  (M (M p.Z.f p.B.f) (M v v) - M 4 (M (M c c) (M c p.S.f))).ok
end Data
end Cert
end
end Sun369

/- RealCert -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Polynomial

lemma P.nonneg {p : P} (h : p.neg 1 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.val x := by
  obtain ⟨a,b,ha,hb,e⟩ := p.sound
  have b0 : b = 0 := unique 1 b 0 (by rw [hb,h]; decide) (by simp) (by simp [hb,h])
  rw [e,b0,map_zero,sub_zero]
  clear ha e
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_nonneg ha hb
  | monomial n k =>
    rw [aeval_def,eval₂_monomial]
    change 0 ≤ (k:ℝ)*x^n
    positivity

def Q.good (a : Q) : Bool := a.a.p.positive && a.b.p.neg 1 == 0

lemma Q.pos {a : Q} (h : a.good = true) (D : J.Den) {x : ℝ} (hx : 0 ≤ x) :
    0 < a.val D x := by
  simp only [good,Bool.and_eq_true,beq_iff_eq] at h
  rw [form]
  exact div_pos (add_pos_of_pos_of_nonneg (P.positive_val h.1 hx)
    (mul_nonneg (P.nonneg h.2 hx) (Real.sqrt_nonneg _))) (a.c.pos hx)

lemma P.initial (p : P) : p.val 0 = (p.pos 0 : ℝ) - p.neg 0 := by
  obtain ⟨a,b,ha,hb,e⟩ := p.sound
  have h (z : ℕ[X]) : aeval (0:ℝ) z = ((z.eval (0:ℕ) : ℕ) : ℝ) := by
    rw [aeval_def]
    simpa using eval₂_at_apply (algebraMap ℕ ℝ) 0 (p := z)
  rw [e,h,h,ha,hb]

def Q.start (p : Q) (n : ℕ) : Bool :=
  let r := p.a.p+p.b.p-P.num n*p.c.j.p
  r.pos 0 == r.neg 0

def initD (D : J.Den) : Bool := D.j.p.pos 0 == D.j.p.neg 0 + 1

lemma Q.initial {p : Q} {D : J.Den} {n : ℕ} (hd : initD D = true)
    (h : p.start n = true) : p.val D 0 = n := by
  have he : D.j.val 0 = 1 := by
    simp only [initD,beq_iff_eq] at hd
    rw [J.val,P.initial,hd]
    push_cast; ring
  rw [form,he,Real.sqrt_one,mul_one,div_eq_iff (p.c.pos le_rfl).ne',← sub_eq_zero]
  let r := p.a.p+p.b.p-P.num n*p.c.j.p
  have hr : r.pos 0 = r.neg 0 := beq_iff_eq.mp h
  change r.val 0 = 0
  rw [P.initial,hr,sub_self]

namespace F
lemma num (n : ℕ) (x s : ℝ) : (OfNat.ofNat n : F).val x s = n := by
  change ((n:ℝ)+((0:ℕ):ℝ)*s)/((1:ℕ):ℝ) = _
  simp
lemma two (x s : ℝ) : (2 : F).val x s = 2 := by simpa using num 2 x s
lemma four (x s : ℝ) : (4 : F).val x s = 4 := by simpa using num 4 x s
lemma one (x s : ℝ) : (1 : F).val x s = 1 := by simpa using num 1 x s
lemma var (x s : ℝ) : (ofP P.v).val x s = x := by
  change (x+((0:ℕ):ℝ)*s)/((1:ℕ):ℝ) = _
  simp
lemma zero {a : F} (h : a.ok = true) (x s : ℝ) : a.val x s = 0 := by
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [val,P.zero u,P.zero v]
  ring
end F

namespace Data
variable (p : Data)
def ev (q : Q) := q.val p.D
def dv (q : Q) (x : ℝ) := (q.diff p.D).val x (Real.sqrt (p.D.j.val x))
def rad (x : ℝ) := Real.sqrt (p.D.j.val x)

lemma ds {x : ℝ} (hx : 0 ≤ x) : (p.rad x)^2 = p.D.j.p.val x :=
  Real.sq_sqrt (p.D.pos hx).le

lemma dev (q : Q) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (p.ev q) (p.dv q x) x := q.deriv p.D hx

lemma mul {x : ℝ} (hx : 0 ≤ x) (a b : F) :
    (F.mul p.D.j.p a b).val x (p.rad x) = a.val x (p.rad x)*b.val x (p.rad x) :=
  F.prod a b (p.ds hx)

lemma checkV (hv : p.idV = true) {x : ℝ} (hx : 0 ≤ x) :
    p.ev p.Z x * (2*(p.ev p.B x*((p.ev p.H x)^2-x*p.dv p.H x)-p.ev p.V x) -
      x*(p.dv p.B x*p.ev p.H x)) + 2*p.ev p.U x = 0 := by
  unfold idV at hv
  have e := F.zero hv x (p.rad x)
  simp only [F.add _ _ hx,F.sub _ _ hx,p.mul hx,F.var,F.two] at e
  rw [sq]
  exact e

lemma checkZ (hz : p.idZ = true) {x : ℝ} (hx : 0 ≤ x) :
    x*p.dv p.Z x + 4*(p.ev p.H x*p.ev p.Z x) = 0 := by
  unfold idZ at hz
  have e := F.zero hz x (p.rad x)
  simp only [F.add _ _ hx,p.mul hx,F.var,F.four] at e
  exact e

def jac (x : ℝ) := p.ev p.J0 x*p.dv p.C x-2*(p.dv p.J0 x*p.ev p.C x)
lemma numW_val {x : ℝ} (hx : 0 ≤ x) : p.numW.val x (p.rad x) = p.jac x := by
  unfold numW
  simp only [F.sub _ _ hx,p.mul hx,F.two]
  rfl
lemma checkS (hw : p.idS = true) {x : ℝ} (hx : 0 ≤ x) :
    p.ev p.Z x*p.ev p.B x*(x*p.jac x)^2 = 4*p.ev p.C x^3*p.ev p.S x := by
  unfold idS at hw
  have e := F.zero hw x (p.rad x)
  simp only [F.sub _ _ hx,p.mul hx,F.var,F.four,p.numW_val hx] at e
  rw [sq,show 4*p.ev p.C x^3*p.ev p.S x =
    4*(p.ev p.C x*p.ev p.C x*(p.ev p.C x*p.ev p.S x)) by ring]
  exact sub_eq_zero.mp e

end Data
end Cert
end
end Sun369

/- Witness -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
def RR (i : Bool) := if i then R₁ else R₀
def UU (i : Bool) := if i then U₁ else U₀

lemma F.n3 (x s : ℝ) : (3 : F).val x s = 3 := by simpa using F.num 3 x s
lemma F.n8 (x s : ℝ) : (8 : F).val x s = 8 := by simpa using F.num 8 x s
lemma F.n9 (x s : ℝ) : (9 : F).val x s = 9 := by simpa using F.num 9 x s
lemma F.n12 (x s : ℝ) : (12 : F).val x s = 12 := by simpa using F.num 12 x s
lemma F.n16 (x s : ℝ) : (16 : F).val x s = 16 := by simpa using F.num 16 x s
namespace Data
variable (p : Data)
def sanity (p : Data) := initD p.D && p.B.good && p.Z.good && p.C.good &&
  p.H.start 0 && p.Z.start 1 && p.B.start 1 && p.C.start 1 && p.J0.start 1

def branch (p : Data) (n o : Q) : Bool :=
  let M := F.mul p.D.j.p
  let x := F.ofP P.v
  n.good && o.good && (p.numW - M x n.f).ok &&
  (1-p.m.f-M (M x x) o.f).ok && (M p.m.f p.C.f - M p.J0.f p.J0.f).ok

def shape (p : Data) (i : Bool) : Bool :=
  let M := F.mul p.D.j.p
  let a := p.m.f
  let b := 1-a
  if i then
    (M 12 p.U.f - M b (a+3)).ok && (M 9 p.S.f - M (M b b) (a+8)).ok
  else
    (M 16 p.U.f - M 3 b).ok && (p.S.f - M b b).ok

structure Valid (i : Bool) : Prop where
  init : p.sanity = true
  hs : ∃ n o, p.branch n o = true
  hu : p.shape i = true
  hv : p.idV = true
  hz : p.idZ = true
  hw : p.idS = true

variable {p} {i : Bool} (h : p.Valid i)
include h

lemma validStart : p.ev p.H 0 = 0 ∧ p.ev p.Z 0 = 1 ∧ p.ev p.B 0 = 1 ∧
    p.ev p.C 0 = 1 ∧ p.ev p.J0 0 = 1 := by
  have e := h.init
  simp only [sanity,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d,_⟩,_⟩,_⟩,a⟩,b⟩,c⟩,f⟩,g⟩ := e
  simpa only [ev,Nat.cast_zero,Nat.cast_one] using
    And.intro (Q.initial d a) (And.intro (Q.initial d b) (And.intro (Q.initial d c) (And.intro (Q.initial d f) (Q.initial d g))))

lemma validPos {x : ℝ} (hx : 0 ≤ x) :
    0 < p.ev p.B x ∧ 0 < p.ev p.Z x ∧ 0 < p.ev p.C x := by
  have e := h.init
  simp only [sanity,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := e
  exact ⟨Q.pos a p.D hx,Q.pos b p.D hx,Q.pos c p.D hx⟩

lemma validBranch {x : ℝ} (hx : 0 < x) : 0 < p.jac x ∧ p.ev p.m x < 1 ∧
    p.ev p.m x * p.ev p.C x = (p.ev p.J0 x)^2 := by
  obtain ⟨n,o,e⟩ := h.hs
  simp only [branch,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨hn,ho⟩,a⟩,b⟩,c⟩ := e
  have u := F.zero a x (p.rad x)
  have v := F.zero b x (p.rad x)
  have w := F.zero c x (p.rad x)
  simp only [F.sub _ _ hx.le,p.mul hx.le,F.var,p.numW_val hx.le,F.one,sub_eq_zero] at u v w
  refine ⟨by rw [u]; exact mul_pos hx (Q.pos hn p.D hx.le),sub_pos.mp ?_,?_⟩
  · change 0 < 1-p.m.f.val x (p.rad x)
    rw [v]
    exact mul_pos (mul_pos hx hx) (Q.pos ho p.D hx.le)
  · rw [sq]
    exact w

lemma validShape {x w : ℝ} (hx : 0 ≤ x) (he : p.ev p.m x = w^2) :
    p.ev p.U x = UU i w ∧ p.ev p.S x = RR i w ^ 2 := by
  have e := h.hu
  have e' : p.m.f.val x (p.rad x) = w^2 := he
  have s := radSq w
  cases i <;> simp only [shape,Bool.false_eq_true,if_false,if_true,Bool.and_eq_true] at e
  all_goals
    have a := F.zero e.1 x (p.rad x)
    have b := F.zero e.2 x (p.rad x)
    simp only [F.sub _ _ hx,F.add _ _ hx,p.mul hx,F.one,F.n3,F.n8,F.n9,F.n12,F.n16,e'] at a b

    change p.U.f.val x (p.rad x) = _ ∧ p.S.f.val x (p.rad x) = _
    simp only [RR,UU,Bool.false_eq_true,if_false,if_true,R₀,U₀,R₁,U₁] 
    constructor
  · linear_combination a/16
  · linear_combination b
  · linear_combination a/12
  · linear_combination b/9 - (1-w^2)^2/9*s
end Data
end Cert
end
end Sun369

/- Certified -/
namespace Sun369.Cert
noncomputable section
def curve1 : Data where
  D := J.den (J.poly [1,80,3000,70080,1143080,13830656,128725740,943154080,5521559138,26067266144,99719925964,309464957920,777239630720,1570285461504,2525572947652,3182074192480,3065352395061,2174690388816,1068313924044,323846022240,45535089600]) (by decide +kernel)
  B := rat [1,28,325,2032,7463,16492,21455,15048,4356] [1,24,229,1104,2807,3528,1715] (by decide +kernel)
  V := rat [0,1,51,1178,16237,148243,941822,4262348,13849834,32198791,52820927,59578682,44202601,19806213,4228112] [1,60,1645,27288,305637,2441988,14332929,62682192,204908403,497407428,881098743,1102750488,920771495,458831100,102942875] (by decide +kernel)
  H := quad [0,-1,-71,-2354,-48411,-691840,-7294345,-58791842,-370345833,-1848316266,-7363836601,-23482975346,-59837091869,-121074998040,-192343559815,-235655598910,-216710413103,-143471617533,-63882640368,-16876319868,-1954081584] [0,0,3,90,1143,8004,33765,88002,138915,121812,45486] [1,82,3165,76448,1295880,16385972,160368168,1244038500,7770100430,39472390720,164068108946,559403746204,1563737283716,3570831919052,6614503163056,9828975085404,11523070989481,10397651073534,6953164021305,3239065713924,936457401852,126272306160] (by decide +kernel)
  Z := quad [13,1027,37953,871647,13940074,164855206,1494147182,10614238754,59937716716,271251391396,987252497192,2888072809352,6758824035510,12536369263290,18151959360098,20041670074382,16265401480167,9130271653881,3161431598535,507989234025] [12,468,7902,75618,450606,1728018,4248594,6434190,5431062,1944810] [25,1875,65975,1447325,22186700,252440900,2210135100,15230921300,83808637750,371310807250,1329453507250,3845044008550,8942082619100,16568659654900,24093411519900,26859902483700,22129813593225,12678738019875,4504606163775,746520585525] (by decide +kernel)
  C := quad [1,48,1028,12960,106935,607968,2445044,7037664,14511595,21190320,21158568,13172544,3891645] [0,0,18] [1] (by decide +kernel)
  J0 := rat [1,24,217,912,1735,1080,-225] [1] (by decide +kernel)
  m := quad [1,48,1028,12960,106935,607968,2445044,7037664,14511595,21190320,21158568,13172544,3891645] [0,0,-18] [1,48,1046,13680,119535,734688,3253964,10452768,24140695,39043440,41931486,26831088,7733961] (by decide +kernel)
  U := quad [0,0,6,528,21942,572640,10528770,145032336,1553907588,13271085312,91856400516,521093266656,2440662180672,9478004327424,30563035991268,81746960876448,180665774957268,327613291096704,482099319515046,566271905400720,517988950057242,355287704114592,171721370583018,52085472152400,7445710591704] [0,0,6,288,6222,79920,679410,4027968,17097024,52471296,115956870,180701280,189270162,120010896,34876818] [1,96,4396,127776,2646466,41563296,514247596,5140730976,42248719711,288933099456,1658013730456,8026487228736,32877184539196,114035853155136,334510595857336,827005293333696,1713158202205231,2947650629232096,4160150973325116,4731423739464096,4226811854379426,2854055666205216,1368500238055836,415021176359136,59814152749521] (by decide +kernel)
  S := quad [0,0,0,0,648,82944,5107536,201502080,5722653240,124628015232,2164948321536,30808497567744,366046576801560,3682387816392960,31697991855380880,235357614088513920,1516589230662394200,8519915408004696960,41866345267959072960,180351196412479833600,681921533392592965128,2263865363751890944512,6595040894845060594800,16833956525416336095360,37556164959462939488040,72971120234629675956096,122882608711802026013184,178207055713106265415680,220717992016016829943560,230945275719305373802752,201237424456509087135408,143229026107956654260352,81046711204489367716680,35037717025768735593600,10859218081464937555008,2146452904005659693568,203082932111286760272] [0,0,0,0,648,57024,2372976,62104320,1146827160,15890551488,171525598704,1478088539136,10337562653328,59333892018048,281481367123584,1108082409854976,3623900451247152,9831338291505024,22030160563669824,40469963190183936,60249595509429480,71467326807274944,65874642225201936,45417220705034496,22007408166486072,6674596423786944,951700503848400] [1,144,10050,452880,14810745,374594688,7624724792,128329704000,1821045520620,22105664182080,232107834845376,2126275121677824,17108927716411500,121561954478467200,765828646378543800,4291281433022840640,21436847816344588710,95615072691007788000,381117730081483814900,1357855078438837821600,4322417573417667135510,12280483549652789831040,31085664120773258145000,69932479112765969515200,139356421224449347312300,244927398284109585059904,377603701608063654608976,507132485189514690307200,588146612339355325898220,582441206740426446929280,485361645382986944156712,333752482743844898870208,184298474962110833618625,78529310459790643518480,24227493482988450384570,4814636388203519726544,462600324612838182681] (by decide +kernel)
theorem idZ1 : curve1.idZ = true := by decide +kernel
theorem idV1 : curve1.idV = true := by decide +kernel
theorem idS1 : curve1.idS = true := by decide +kernel
def curve0 : Data where
  D := J.den (J.poly [1,180,15350,824580,31292825,891773136,19800445560,350742452400,5033930266258,59111260196184,570978736242484,4544521895038680,29749705652180810,159294304163479824,690782776679135832,2388541227771893040,6430294167052405581,12988554943196179476,18516148744744685574,16608828526544261700,7049172473808990525]) (by decide +kernel)
  B := rat [1,41,670,5438,21825,34425] [1,27,231,637] (by decide +kernel)
  V := rat [0,1,37,518,3210,6541,-11119,-35092] [1,67,1893,29231,266483,1435161,4231591,5274997] (by decide +kernel)
  H := quad [0,-1,-79,-2677,-49351,-492858,-1485942,26424886,405587938,2782547995,10870025029,23404314975,21659943525] [0,0,12] [1,117,6312,207900,4663985,75241953,897798776,8019598176,53602758099,264641571495,937493647072,2255066663364,3298833591675,2214695758275] (by decide +kernel)
  Z := quad [13,1599,90348,3104944,72408345,1209959079,14904396512,137022528024,940105408719,4753808141117,17219360687220,42305482573752,63180624237003,43312328984925] [12,396,4212,14196] [25,2975,164100,5555400,128772525,2157917775,26890266800,252221614600,1780129092675,9333244639725,35317045010700,91284881655600,144358716389175,105407778917925] (by decide +kernel)
  C := quad [1,108,5298,156060,3077695,42924888,436191484,3277724184,18260393615,74461221180,213525708658,389786793804,342896670225] [0,0,128] [1] (by decide +kernel)
  J0 := rat [1,54,1127,11412,55535,95670,-55255] [1] (by decide +kernel)
  m := quad [1,108,5298,156060,3077695,42924888,436191484,3277724184,18260393615,74461221180,213525708658,389786793804,342896670225] [0,0,-128] [1,108,5426,167580,3541695,53938008,606751484,5078244888,31377623695,139557515580,424035841266,790146079308,682740290961] (by decide +kernel)
  U := quad [0,0,24,2160,87000,2064960,31980000,337597632,2459480640,12205555200,39470649864,75067366032,63720678888] [0,0,24] [1,108,5426,167580,3541695,53938008,606751484,5078244888,31377623695,139557515580,424035841266,790146079308,682740290961] (by decide +kernel)
  S := quad [0,0,0,0,32768,5308416,404783104,19303759872,645148180480,16045350322176,307747691692032,4653996853690368,56252320571326464,547442258682839040,4299432606980767744,27182283588646207488,137303209281695383552,546533024612928454656,1676415671135949946880,3823062210342944243712,6103092174152230469632,6085279352175117926400,2851695411923959382016] [0,0,0,0,32768,2359296,73662464,1302331392,14254735360,98859220992,423911358464,1026650013696,1074073665536] [1,198,18871,1151460,50467315,1689780366,44877744133,968912965296,17290058831770,257885559977580,3238258280337046,34371916999529688,308782480237023286,2344530658352729580,14983232354491619770,80003845178671291056,352901393725376914933,1264641470248583065806,3591832864999062465315,7785883853818812863460,12109206653884044329031,12041280581329011729798,5754744504956925164241] (by decide +kernel)
theorem idZ0 : curve0.idZ = true := by decide +kernel
theorem idV0 : curve0.idV = true := by decide +kernel
theorem idS0 : curve0.idS = true := by decide +kernel

def deriv1 : Q := quad [36,3744,185580,5834880,130657284,2217881952,29659901724,320602288320,2851579063224,21137198150592,131761951577208,695113909526016,3116244956137416,11898426354070464,38713756480637112,107221360776409728,252070749057022740,500679027408775968,834459432582387996,1155783695944807296,1312814677673019060,1200541177666441440,860995006449809580,465678445137658560,178343649283677840,43046107384487040,4916654802259200] [36,2304,68220,1239840,15471684,140485824,959618052,5026949280,20397377700,64280863872,156713749668,292265082720,408469696380,413256945600,285178242780,119792221920,23040764280] [1,44,852,9552,68654,331016,1089088,2439168,3638609,3440588,1855596,432432] (by decide +kernel)
def gap1 : Q := quad [18,720,12600,126720,808920,3415104,9629100,17853120,20772918,13658544,3842316] [18] [1,48,1046,13680,119535,734688,3253964,10452768,24140695,39043440,41931486,26831088,7733961] (by decide +kernel)
theorem valid1 : curve1.Valid true :=
  ⟨by decide +kernel, ⟨deriv1,gap1,by decide +kernel⟩,by decide +kernel,
    idV1,idZ1,idS1⟩

def deriv0 : Q := quad [256,59904,6744832,486438912,25236003840,1002643716096,31712106235904,819386905116672,17611129528868096,318956870504913408,4913036182306609920,64784545453962252288,734459808551669071872,7176220660728151695360,60474359699296931907584,439132775429830887825408,2740510630927645178145536,14632698824366776808136192,66399138401079588289163520,253651142054040084934686720,805106477534024854088442880,2084881169171008264203233280,4291469220947141690955673600,6753475269411983594887127040,7630718447609808178103105280,5511202945168523878270656000,1910942958819905436954528000] [256,36864,2499072,105864192,3136192000,68886263808,1160293550592,15284462662656,159098381623296,1312620892692480,8552433348011520,43528292518855680,169581764008665600,488665541396551680,981735962542927360,1227851393701800960,719744998108512000] [1,99,4429,118179,2089434,25696062,224236826,1388033046,5970243845,16985844639,28753815225,21927680775] (by decide +kernel)
def gap0 : Q := quad [128,11520,464000,11013120,170560000,1800520704,13117230080,65096294400,210510132608,400359285504,339843620736] [128] [1,108,5426,167580,3541695,53938008,606751484,5078244888,31377623695,139557515580,424035841266,790146079308,682740290961] (by decide +kernel)
theorem valid0 : curve0.Valid false :=
  ⟨by decide +kernel, ⟨deriv0,gap0,by decide +kernel⟩,by decide +kernel,
    idV0,idZ0,idS0⟩
end
end Sun369.Cert

/- Branch -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert.Data
variable (p : Data)
def fn (q : Q) (t : ℝ) := p.ev q t⁻¹
def Bp (t : ℝ) := p.fn p.B t*t^2
def Hp (t : ℝ) := p.fn p.H t/t
def W (t : ℝ) := Wgt p.Bp t
def w (t : ℝ) := p.fn p.J0 t / Real.sqrt (p.fn p.C t)
def vr (t : ℝ) := p.jac t⁻¹/(2*p.fn p.C t*Real.sqrt (p.fn p.C t)*t^2)
variable {p} {i : Bool} {t : ℝ}
lemma dfn (p : Data) (q : Q) (ht : 0 < t) :
    HasDerivAt (p.fn q) (p.dv q t⁻¹ * (-1/t^2)) t :=
  (p.dev q (inv_pos.mpr ht).le).comp t ((hasDerivAt_id' t).inv ht.ne')

variable (h : p.Valid i)
include h

lemma ps (ht : 0 < t) : 0 < p.Bp t ∧ 0 < p.fn p.Z t ∧ 0 < p.fn p.C t := by
  obtain ⟨b,z,c⟩ := validPos h (inv_pos.mpr ht).le
  exact ⟨mul_pos b (by positivity),z,c⟩

lemma wD (ht : 0 < t) : HasDerivAt p.w (p.vr t) t := by
  have hc := (ps h ht).2.2
  have hr := Real.sqrt_pos.mpr hc
  convert! (p.dfn p.J0 ht).div ((p.dfn p.C ht).sqrt hc.ne') hr.ne' using 1
  rw [Real.sq_sqrt hc.le]
  unfold vr jac
  change (p.fn p.J0 t*p.dv p.C t⁻¹-2*(p.dv p.J0 t⁻¹*p.fn p.C t)) / _ = _
  field_simp
  simp only [one_div]
  linear_combination 2*p.dv p.J0 t⁻¹*Real.sq_sqrt hc.le

lemma vrPos (ht : 0 < t) : 0 < p.vr t := by
  have hc := (ps h ht).2.2
  exact div_pos (validBranch h (inv_pos.mpr ht)).1 (by positivity)

lemma wSq (ht : 0 < t) : p.ev p.m t⁻¹ = p.w t ^ 2 := by
  have hc := (ps h ht).2.2
  rw [w,div_pow,Real.sq_sqrt hc.le,eq_div_iff hc.ne']
  exact (validBranch h (inv_pos.mpr ht)).2.2

lemma arg {a : ℝ} (ha : 0 < a) (hw : p.w a = 0) (ht : a ≤ t) :
    p.w t ∈ Ico (0:ℝ) 1 := by
  have m : MonotoneOn p.w (Ioi (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (wD h hx).continuousAt.continuousWithinAt
    · exact fun x hx => (wD h (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : 0 < x := interior_subset hx
      rw [(wD h hh).deriv]
      exact (vrPos h hh).le
  have e := (validBranch h (inv_pos.mpr (ha.trans_le ht))).2.1
  rw [wSq h (ha.trans_le ht)] at e
  exact ⟨hw ▸ m ha (ha.trans_le ht) ht, by nlinarith⟩

lemma speedD (ht : 0 < t) (hi : p.w t ∈ Ico (0:ℝ) 1) :
    HasDerivAt p.w (speed (p.fn p.Z) t * RR i (p.w t) / Wgt p.Bp t) t := by
  obtain ⟨hb,hz,hc⟩ := ps h ht
  obtain ⟨_,hs⟩ := validShape h (inv_pos.mpr ht).le (wSq h ht)
  have hw := p.checkS h.hw (inv_pos.mpr ht).le
  rw [hs] at hw
  have hr : 0 < RR i (p.w t) := by
    have := R₀_pos hi
    have := radPos (p.w t)
    cases i
    · exact R₀_pos hi
    · change 0 < R₀ (p.w t)*Sun369.rad (p.w t)/3
      positivity
  convert! wD h ht using 1
  have ha := vrPos h ht
  unfold speed Wgt
  apply (sq_eq_sq₀ (by positivity) ha.le).mp
  unfold vr
  rw [div_pow,mul_pow,inv_pow,Real.sq_sqrt hz.le,Real.sq_sqrt hb.le,div_pow,
    mul_pow,mul_pow,Real.sq_sqrt hc.le]
  unfold Bp at hb ⊢
  have he : p.fn p.Z t*p.fn p.B t*(t⁻¹*p.jac t⁻¹)^2 =
      4*p.fn p.C t^3*RR i (p.w t)^2 := hw
  have hp : 0 < p.fn p.B t := (validPos h (inv_pos.mpr ht).le).1
  field_simp at he ⊢
  grind only
end Cert.Data
end
end Sun369

/- Transfer -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert.Data
variable {p : Data} {i : Bool} {t : ℝ} (h : p.Valid i)
include h

lemma gp (ht : 0 < t) (hi : p.w t ∈ Ico (0:ℝ) 1) :
    Gauge (RR i) (UU i) p.W (p.fn p.V) p.w (rt (p.fn p.Z)) (speed (p.fn p.Z))
      (drift p.Bp p.Hp) t := by
  obtain ⟨hb,hz,_⟩ := ps h ht
  have hr : RR i (p.w t) ≠ 0 := by
    have := R₀_pos hi
    have := radPos (p.w t)
    cases i
    · exact (R₀_pos hi).ne'
    · change R₀ (p.w t)*Sun369.rad (p.w t)/3 ≠ 0
      positivity
  have db := (p.dfn p.B ht).mul ((hasDerivAt_id' t).pow 2)
  have dh := (p.dfn p.H ht).div (hasDerivAt_id' t) ht.ne'
  refine pullGauge hb hz hr db ?_ dh (speedD h ht hi) ?_
  · convert! p.dfn p.Z ht using 1
    have e := p.checkZ h.hz (inv_pos.mpr ht).le
    change t⁻¹ * p.dv p.Z t⁻¹ + 4*(p.fn p.H t*p.fn p.Z t) = 0 at e
    unfold Hp
    field_simp at e ⊢
    grind only
  · obtain ⟨hu,_⟩ := validShape h (inv_pos.mpr ht).le (wSq h ht)
    have e := p.checkV h.hv (inv_pos.mpr ht).le
    rw [hu] at e
    change p.fn p.Z t * (2*(p.fn p.B t*((p.fn p.H t)^2-t⁻¹*p.dv p.H t⁻¹)-p.fn p.V t) -
      t⁻¹*(p.dv p.B t⁻¹*p.fn p.H t)) + 2*UU i (p.w t) = 0 at e
    simp only [Bp,Hp,Pi.pow_apply]
    field_simp at e ⊢
    simp only [one_div] at e ⊢
    grind only

omit h in
lemma lim (p : Data) (q : Q) : Tendsto (p.fn q) atTop (𝓝 (p.ev q 0)) :=
  (q.cont p.D).tendsto.comp tendsto_inv_atTop_zero

omit h in
lemma Wfactor (p : Data) (ht : 0 < t) : p.W t = Real.sqrt (p.fn p.B t)*t := by
  unfold W Wgt Bp
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq ht.le]

lemma pull {a : ℝ} (ha : 0 < a) (he : p.fn p.J0 a = 0) :
    Pull (RR i) (UU i) p.W (p.fn p.V) p.w (rt (p.fn p.Z)) (speed (p.fn p.Z))
      (drift p.Bp p.Hp) a := by
  have hw : p.w a = 0 := by rw [w,he,zero_div]
  have hi := fun t ht => arg h ha hw (t := t) ht
  obtain ⟨eh,ez,eb,ec,ej⟩ := validStart h
  have e := (p.lim p.Z).sqrt
  rw [ez,Real.sqrt_one] at e
  refine ⟨hi,fun t ht => gp h (ha.trans_le ht) (hi t ht),?_,?_,?_,?_,hw,?_⟩
  · simpa only [ec,ej,Real.sqrt_one,div_one] using! (p.lim p.J0).div
      (p.lim p.C).sqrt (by rw [ec,Real.sqrt_one]; norm_num)
  · simpa using! e.sqrt
  · simpa using! e.inv₀ one_ne_zero
  · have l := (p.lim p.B).sqrt.mul (p.lim p.H)
    rw [eh,mul_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change _ = p.W t * (p.fn p.H t / t)
    rw [Wfactor p ht]
    field_simp
  · have e := (ps h ha).2.1
    unfold rt speed
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),mul_inv_cancel₀ (Real.sqrt_pos.mpr e).ne']

lemma evaluate {a L M : ℝ} {f u v : ℝ → ℝ} (ha : 0 < a) (he : p.fn p.J0 a = 0)
    (s : Restriction p.W (p.fn p.V) f u v a)
    (hc : L + 2*M*p.Hp a = 0) :
    L*f a + M*(u a/p.W a) = (-M*(if i then Real.sqrt 6 else Real.sqrt 2)/p.W a)/Real.pi := by
  have m : Model (RR i) (UU i) (if i then Real.sqrt 6 else Real.sqrt 2) := by
    cases i
    · exact model₀
    · exact model₁
  apply weighted s (pull h ha he) m
  change L*p.W a+2*M*(p.W a*p.Hp a) = 0
  linear_combination p.W a * hc

end Cert.Data
end
end Sun369

/- Rows -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
abbrev Vec (α : Type) := Fin 4 → α
structure Path where
  A : Vec (Vec Q)
  N : Vec Q
  T : Vec Q
  I : Q
  L : Q
  K : Q
  c : Q
  z : Q

def sum4 {α : Type} [Add α] (f : Vec α) := f 0 + f 1 + f 2 + f 3
def check4 (f : Vec Bool) := f 0 && f 1 && f 2 && f 3

lemma sum4_eq (f : Vec ℝ) : sum4 f = ∑ j, f j := by
  simp [sum4,Fin.sum_univ_succ,add_assoc]
lemma all4 {f : Vec Bool} (h : check4 f = true) (j : Fin 4) : f j = true := by
  simp only [check4,Bool.and_eq_true] at h
  fin_cases j
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
def unit0 (j : Fin 4) : ℝ := if j = 0 then 1 else 0
def wt (a : ℝ) : Vec ℝ := ![1,a,a,0]

namespace Path
variable (r : Path) (p : Data)
def cov (l : Vec Q) (j : Fin 4) : F :=
  let M := F.mul p.D.j.p
  sum4 (fun k => M (l k).f (r.A k j).f) - M (F.ofP P.v) ((l j).diff p.D)

def checkCol (a : ℕ) (j : Fin 4) : Bool :=
  let M := F.mul p.D.j.p
  let x := F.ofP P.v
  let s := r.A 0
  let e : Vec F := ![1,0,0,0]
  let w : Vec F := ![1,F.ofP (P.num a),F.ofP (P.num a),0]
  let d := M x (p.B.diff p.D)
  ((r.N j).f + M r.L.f (e j) - M r.K.f (s j).f - w j).ok &&
  (M 2 (M r.I.f (r.cov p r.N j)) + M (M x (r.I.diff p.D)) (r.N j).f).ok &&
  (M 2 (M p.B.f (r.cov p s j) - (r.T j).f - M 2 (M p.V.f (e j))) - M d (s j).f).ok &&
  (r.cov p r.T j - M 2 (M p.V.f (s j).f)).ok

def Valid (a : ℕ) : Prop := (r.I.good && r.I.start 1 && r.K.good &&
    (r.A 0 0).start 0 && (r.N 0).start 0 && (r.T 0).start 0 &&
    check4 (r.checkCol p a)) = true

def conn (l : Vec Q) (j : Fin 4) (x : ℝ) :=
  (∑ k, p.ev (l k) x * p.ev (r.A k j) x) - x * p.dv (l j) x

lemma cov_val (l : Vec Q) (j : Fin 4) {x : ℝ} (hx : 0 ≤ x) :
    (r.cov p l j).val x (p.rad x) = r.conn p l j x := by
  unfold cov conn
  rw [← sum4_eq]
  simp only [sum4,F.sub _ _ hx,F.add _ _ hx,p.mul hx,F.var]
  rfl

lemma evalF (a : ℕ) (x s : ℝ) : (F.ofP (P.num a)).val x s = a := F.num a x s
lemma evalE (j : Fin 4) (x s : ℝ) : ((![1,0,0,0] : Vec F) j).val x s = unit0 j := by
  fin_cases j <;> norm_num [unit0,F.one,show (0 : F).val x s = 0 by simpa using F.num 0 x s]
lemma evalW (a : ℕ) (j : Fin 4) (x s : ℝ) :
    ((![1,F.ofP (P.num a),F.ofP (P.num a),0] : Vec F) j).val x s = wt a j := by
  fin_cases j <;> norm_num [wt,F.one,evalF,show (0 : F).val x s = 0 by simpa using F.num 0 x s]

variable {r p} {a : ℕ} (h : r.Valid p a)
include h
lemma basic : r.I.good = true ∧ r.I.start 1 = true ∧ r.K.good = true ∧
    (r.A 0 0).start 0 = true ∧ (r.N 0).start 0 = true ∧ (r.T 0).start 0 = true := by
  simp only [Valid,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2⟩

lemma equations {x : ℝ} (hx : 0 ≤ x) (j : Fin 4) :
    p.ev (r.N j) x + p.ev r.L x * unit0 j - p.ev r.K x * p.ev (r.A 0 j) x = wt a j ∧
    2*(p.ev r.I x*r.conn p r.N j x) + x*p.dv r.I x*p.ev (r.N j) x = 0 ∧
    2*(p.ev p.B x*r.conn p (r.A 0) j x - p.ev (r.T j) x - 2*(p.ev p.V x * unit0 j)) -
      x*p.dv p.B x * p.ev (r.A 0 j) x = 0 ∧
    r.conn p r.T j x = 2*(p.ev p.V x * p.ev (r.A 0 j) x) := by
  have e := all4 (f := r.checkCol p a) (Bool.and_eq_true _ _ |>.mp h).2 j
  simp only [checkCol,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a1,a2⟩,a3⟩,a4⟩ := e
  have h1 := F.zero a1 x (p.rad x)
  have h2 := F.zero a2 x (p.rad x)
  have h3 := F.zero a3 x (p.rad x)
  have h4 := F.zero a4 x (p.rad x)
  simp only [F.sub _ _ hx,F.add _ _ hx,p.mul hx,F.var,F.two,r.cov_val p _ _ hx,evalE,evalW]
    at h1 h2 h3 h4
  exact ⟨sub_eq_zero.mp h1,h2,h3,sub_eq_zero.mp h4⟩
end Path
end Cert
end
end Sun369

/- Paths -/
namespace Sun369.Cert
noncomputable section
def path0 : Path where
  A := ![
    ![
    rat [] [1] (by decide +kernel),
    rat [-1,-29,-307,-1167] [1,38,536,3338,7735] (by decide +kernel),
    rat [-2,-32,-150] [1,29,271,819] (by decide +kernel),
    rat [] [1] (by decide +kernel)],
    ![
    rat [0,-2,-116,-2830,-37240,-278430,-1118676,-1883538] [1,72,2260,40176,440662,3044232,12898452,30544704,30812481] (by decide +kernel),
    rat [0,-6,-498,-18672,-414576,-6000492,-58652772,-386798016,-1657918368,-4187156958,-4743217818] [1,103,4811,134309,2486618,32018198,292235302,1888438234,8456180853,24951736947,43581079359,34047791505] (by decide +kernel),
    rat [0,-10,-568,-13586,-175232,-1282254,-5028168,-8227350] [1,72,2260,40176,440662,3044232,12898452,30544704,30812481] (by decide +kernel),
    rat [-1,-75,-2357,-40951,-429875,-2748177,-9949335,-15730605] [1,74,2394,44010,500948,3603310,15938214,39456606,41572395] (by decide +kernel)],
    ![
    rat [0,0,12,384,4728,26496,56700] [1,69,2029,32745,311203,1730655,5177199,6358131] (by decide +kernel),
    rat [0,6,366,9534,137910,1198674,6267114,18260586,22878450] [1,87,3356,75132,1073078,10115634,62781244,246653388,554508273,540441135] (by decide +kernel),
    rat [0,2,182,6042,103230,1012582,5786434,17948670,23330250] [1,85,3196,69556,962950,8772838,52473468,198224580,427893633,400562253] (by decide +kernel),
    rat [-2,-108,-2542,-33752,-271870,-1315884,-3479058,-3744144] [1,74,2394,44010,500948,3603310,15938214,39456606,41572395] (by decide +kernel)],
    ![
    rat [0,0,4,580,29440,781600,12515944,128088712,847972896,3528640128,8419594356,8811399060] [1,104,4978,144864,2852591,40019120,409853564,3084448928,16905709167,65689018152,171347774130,268617404736,190751266305] (by decide +kernel),
    rat [0,-2,-132,-2328,55764,3638262,87903384,1289679488,12740388456,87240442314,411137331372,1278602504856,2370586641156,1989509236290] [1,122,6935,243308,5883273,103679198,1372667959,13863438280,107263342811,632169942038,2790735380061,8936443881996,19590425352603,26266002196050,16213857635925] (by decide +kernel),
    rat [0,-2,-158,-4014,5630,2604428,68712244,968378884,8569865244,49210769942,178981403978,376257340938,349477999110] [1,113,5914,189666,4156367,65692439,770025644,6773131004,44665749519,217840400655,762548937498,1810747371906,2608307908929,1716761396745] (by decide +kernel),
    rat [0,-18,-2020,-102150,-3053320,-59139010,-754579964,-5861998310,-14908587504,242567074330,3601819755108,25672018713470,113902588706680,320079924468666,525468564255996,386088203069550] [1,142,9466,393110,11380518,243485686,3981629762,50751604478,509444892680,4039009681738,25195098416622,122278616208674,452276222578074,1231290902509746,2324262608643798,2714483352559050,1475461044869175] (by decide +kernel)]]
  N := ![
    rat [0,-16,-336,-2128,-3792] [5,160,2070,12960,32805] (by decide +kernel),
    rat [8,112,456,576] [5,115,1035,3645] (by decide +kernel),
    rat [-4,-176,-2472,-13200,-21780] [5,160,2070,12960,32805] (by decide +kernel),
    rat [] [1] (by decide +kernel)]
  T := ![
    rat [0,0,18,2090,106350,3162518,61449044,822574724,7763132732,51759739596,239282890106,731256410034,1330544293494,1092486681918] [1,123,6946,238238,5532343,91779269,1118228668,10124344868,68073254431,335501299605,1177355304706,2783847969630,3971906665545,2579932457739] (by decide +kernel),
    rat [0,-8,-820,-37212,-961032,-14633488,-102719308,725161420,28555269264,385749049016,3246033658484,18637253188284,73621267865592,192716331086304,302351356229004,215855934429780] [1,141,9245,373721,10411037,211611673,3240504665,38053698757,345360898835,2421389193143,13002605324231,52493853920763,154156371018895,310701329856099,384050850810627,219294258907815] (by decide +kernel),
    rat [0,-6,-568,-22652,-477528,-4937482,4535312,903102200,13910666256,118529122438,637214866472,2157907466436,4227619385160,3666839877450] [1,123,6946,238238,5532343,91779269,1118228668,10124344868,68073254431,335501299605,1177355304706,2783847969630,3971906665545,2579932457739] (by decide +kernel),
    rat [5,500,23230,663260,12964575,182787080,1905931700,14805380920,84997493235,351446812740,992340715950,1715150244780,1369005302025] [1,114,5936,186478,3932297,58582004,631643464,4962009116,28160275971,112480749562,299801529864,478063672086,344261002995] (by decide +kernel)]
  I := rat [1,60,1524,21380,180966,944580,2961364,5083260,3651921] [1,64,1852,31680,350406,2566080,12150972,34012224,43046721] (by decide +kernel)
  L := rat [5,176,2406,15088,36597] [5,160,2070,12960,32805] (by decide +kernel)
  K := rat [12,456,6432,40056,92820] [5,115,1035,3645] (by decide +kernel)
  c := rat [0,4,72,340] [1,27,231,637] (by decide +kernel)
  z := rat [0,1,27,243,729] [1,44,722,5252,14365] (by decide +kernel)
theorem pathOk0 : path0.Valid curve0 4 := by unfold Path.Valid; decide +kernel
def path1 : Path where
  A := ![
    ![
    rat [] [1] (by decide +kernel),
    rat [-1,-22,-193,-868,-2191,-3166,-2079] [1,28,323,1982,6959,13940,14749,6370] (by decide +kernel),
    rat [-4,-80,-592,-1960,-2812,-1512] [1,26,269,1404,3851,5194,2695] (by decide +kernel),
    rat [] [1] (by decide +kernel)],
    ![
    rat [0,-2,-112,-2854,-43856,-454090,-3353632,-18243838,-74429024,-229511558,-534176752,-926780786,-1165049168,-1003936302,-530297472,-129243114] [1,64,1884,33840,414840,3677768,24372588,123040328,477625602,1428215856,3272349588,5670212704,7261005968,6615701064,4022697636,1447033896,229078773] (by decide +kernel),
    rat [0,-6,-468,-17058,-386064,-6081312,-70833840,-632743536,-4437138624,-24801385500,-111557004216,-405876823236,-1195876380576,-2845400563152,-5426299646256,-8182148317728,-9540320522304,-8297675333358,-5066156148372,-1935777674250,-347952450384] [1,86,3476,87788,1553639,20480662,208672512,1682910856,10913060122,57479055700,247346599816,871708127328,2513922161726,5908739810340,11232911549088,17066414081784,20357256240021,18570277801142,12448210766148,5746721860404,1620788377131,208461683430] (by decide +kernel),
    rat [0,-10,-548,-13694,-206752,-2106986,-15339716,-82377230,-332155168,-1013272462,-2334680300,-4011524074,-4994557504,-4261468158,-2227361580,-536594058] [1,64,1884,33840,414840,3677768,24372588,123040328,477625602,1428215856,3272349588,5670212704,7261005968,6615701064,4022697636,1447033896,229078773] (by decide +kernel),
    rat [-3,-171,-4350,-65502,-652125,-4537701,-22737780,-83285460,-223961517,-439600581,-617718798,-594364878,-353870451,-98749611] [1,57,1476,22994,240551,1785991,9693998,39018708,116793255,257982223,412338208,459961658,335963793,142181649,25783758] (by decide +kernel)],
    ![
    rat [0,0,0,0,24,816,11856,96096,476352,1491744,2948784,3562656,2405928,698544] [1,62,1753,29932,344473,2823474,16974665,75908200,253119179,624208226,1115205347,1389873708,1130428827,528463278,104126715] (by decide +kernel),
    rat [0,0,0,12,720,19716,326472,3651324,29180352,171937908,759814104,2536954788,6397451664,12085428684,16806724344,16674988884,11162121696,4517166780,835109352] [1,80,2991,69438,1121756,13392464,122482980,877674256,4997517542,22795488032,83568388090,245970948748,578127690908,1073856543888,1550177289700,1694968712128,1348825388193,731637126576,239534716239,35194829670] (by decide +kernel),
    rat [0,4,248,7084,123752,1479780,12841288,83624652,416577752,1602404108,4767229576,10908786084,18949151768,24426069740,22520544056,13960345572,5176674216,859209120] [1,76,2687,58688,886860,9840248,83025204,544233264,2807150118,11466134560,37127835930,94925962720,189835793996,292205217320,337546319284,281268942768,158387902785,53395131636,8017757055] (by decide +kernel),
    rat [-3,-165,-4161,-63759,-663243,-4957149,-27484737,-115092783,-367151553,-893259639,-1646815131,-2263227669,-2244736881,-1510261767,-607854051,-106740909] [1,65,1945,35543,443691,4009321,27109089,139788575,554964893,1699571467,3994508307,7112436221,9376053761,8809393547,5530766259,2054631501,335188854] (by decide +kernel)],
    ![
    rat [0,0,0,0,12,1296,58404,1531488,26757936,334557888,3122495664,22331388192,124370249256,544288194336,1878175853592,5101763548320,10833811661040,17749843778880,21953628476976,19789383612384,12249892397484,4649894528976,815183121636] [1,92,3999,109238,2104095,30395864,341976793,3071585374,22399160826,134161902520,665153549574,2742751595068,9427905844366,27015272485488,64383720154338,127006087652412,205746218062965,270470417982156,283483319862699,230752394806734,140109157374435,59417346244824,15590181992949,1886865327270] (by decide +kernel),
    rat [0,0,0,-6,-372,-8202,-4128,4163550,120936756,2031066690,24063734784,215815559460,1517229372024,8527746176892,38760101002176,143314785852444,431850093391080,1058504032595940,2098571979547392,3331941495604482,4170950331218748,4019954720580846,2875023451317600,1435542624876006,446278221051300,64978575805818] [1,102,4948,151922,3314838,54708690,709794376,7427539830,63822634027,456120883244,2736209458452,13867360445364,59633084198212,218128119475044,679257255967600,1799411743228460,4045332063685575,7685085864544542,12256986102472956,16258629384553338,17700880248996102,15522894685814634,10672491473274888,5523729818091966,2015834933433645,460063826307504,49058498509020] (by decide +kernel),
    rat [0,-2,-168,-6634,-163520,-2813998,-35754232,-344681238,-2532895600,-13809392180,-49783448112,-48485492036,813110595232,7150516267076,36124748964592,132556114248180,374722832530496,830965514843862,1447019921944536,1959141383369166,2020236110867232,1532122632178506,805088692912392,261720348989058,39649255609392] [1,100,4746,142242,3021988,48430242,608288750,6141754222,50733588541,347142628242,1984839538820,9539760919380,38686607650224,132608786786164,384212864326268,939243846227484,1930015840979979,3313507126662408,4710455062412562,5473793551512042,5104444834317996,3718566948114378,2032129683070326,780199129963926,186586924540599,20755518599970] (by decide +kernel),
    rat [0,-14,-1532,-80108,-2664140,-63271374,-1142108960,-16282546448,-188055333984,-1790571447038,-14227473030236,-95127137280828,-538035982674092,-2581083251753006,-10503774854288160,-36169123357580288,-104764386131194400,-252503321300673882,-496657829101173620,-767474459386455588,-849071325981833188,-449502371251883706,533463408841035072,1747454450934382608,2509248282943010688,2371817925271670886,1554630112076109516,687157898961456972,185519682151673436,23209193370130614] [1,120,6894,252460,6619791,132361256,2098610544,27089587000,290056362217,2611584046936,19974897654882,130776927982388,737052132851823,3590508867898408,15160045631734972,55567739461745680,176907680706944859,488923292069755112,1171124391241382258,2424482164702251988,4320008549808847813,6586959755616636600,8527273276831812696,9274194480400831032,8354010568133319867,6111977010290394696,3533164308101616894,1549300737542303052,482853350670445629,94944562530951672,8814176898787260] (by decide +kernel)]]
  N := ![
    rat [0,-36,-468,-2052,-3348,-1296] [5,85,550,1670,2505,2025] (by decide +kernel),
    rat [18,414,3870,18738,49302,66906,39690,8262] [5,125,1295,7175,23015,43775,48765,26325] (by decide +kernel),
    rat [-18,-594,-7650,-49842,-175662,-327726,-287550,-84078] [5,125,1285,7005,21915,40435,43755,22275] (by decide +kernel),
    rat [] [1] (by decide +kernel)]
  T := ![
    rat [0,0,-2,-190,-8476,-235228,-4537214,-64363466,-692470708,-5731581116,-36457497620,-173903698636,-570784859192,-822811739288,3682962080516,33087240915916,142360401165880,426205399690376,959212608262966,1658552038586026,2202681492542356,2212950649210100,1629418259028314,830080069813470,261505616275260,38383468402356] [1,107,5442,175058,3998084,68985552,934315118,10186937710,90988079589,673942044931,4174829450644,21750427846260,95614582782992,355082080888024,1113178683052572,2938146499637212,6498131930689339,11956408508276481,18118431865286410,22298999044475930,21862351831952940,16613115757121240,9394968521011094,3704760608717910,904094749670175,102086699108625] (by decide +kernel),
    rat [0,2,230,12620,440328,10987610,209125890,3162437496,39086572368,403112984090,3523971561718,26426415441108,171520959424088,969572806884754,4791608904379266,20735452639665296,78545659105913440,259910709204132582,748711760288759618,1868689349891276084,4016954882571804472,7382521978512433518,11495680131218360470,14995939977547501432,16151435609582401616,14088427554390844798,9689376713235121122,5051324497178609964,1874103155997482088,440489755991454246,49261292316691686] [1,125,7490,286456,7855153,164482569,2734963542,37076352096,417503845685,3958756044249,31928755261346,220696819390200,1314612201933013,6774540662261189,30278868882724326,117528927427103104,396250591181212451,1159330731540967719,2937333995343507414,6423457896896363880,12067280219739377299,19351432465804202667,26268198321894113362,29851151238638675232,27986202357758321383,21221752009725080387,12660873946924734790,5706027656365007272,1820714153557852455,365304744367064775,34505304298715250] (by decide +kernel),
    rat [0,-22,-2074,-92738,-2616594,-52276574,-786630758,-9256951086,-87308567102,-670961607944,-4247929132932,-22311592429268,-97586142966260,-355756206722844,-1079056811911436,-2710326962243804,-5591574897431292,-9354187918975622,-12438859514399042,-12728114237709770,-9442752220829146,-4405375957545510,-597105773585838,679773778670826,445103392066074,90814556927556] [1,107,5442,175058,3998084,68985552,934315118,10186937710,90988079589,673942044931,4174829450644,21750427846260,95614582782992,355082080888024,1113178683052572,2938146499637212,6498131930689339,11956408508276481,18118431865286410,22298999044475930,21862351831952940,16613115757121240,9394968521011094,3704760608717910,904094749670175,102086699108625] (by decide +kernel),
    rat [15,1290,52395,1336770,24038205,324073230,3401905905,28510596390,194085072630,1086315699300,5041965174030,19517516728020,63231905350170,171684601505820,390373306016130,740983984597260,1166975673479595,1509720929731890,1579817875425975,1305979481323530,821901212979705,370257578482230,106321385833245,14601591252270] [1,96,4357,124350,2504179,37847380,445781759,4194195798,32054165514,201267550288,1046073260978,4520158712252,16266966334374,48721045624600,121062732696382,248111785329692,415630746325701,561714248118192,601152646940505,495963887046278,302981246073751,128430393581364,33518523992499,4023942192270] (by decide +kernel)]
  I := rat [1,55,1377,20775,210737,1518359,8002969,31315807,91376427,198003165,314615483,358251005,281475747,143188437,41899851,5294205] [1,51,1189,16799,160837,1106015,5653049,21937019,65465075,151118121,269370911,366499245,370781127,264951621,120228867,26198073] (by decide +kernel)
  L := rat [5,121,1018,3722,5853,3321] [5,85,550,1670,2505,2025] (by decide +kernel)
  K := rat [12,252,1980,7164,11760,7056] [5,60,250,420,405] (by decide +kernel)
  c := rat [0,4,72,488,1552,2340,1352] [1,24,229,1104,2807,3528,1715] (by decide +kernel)
  z := rat [0,0,0,1,24,225,1040,2475,2904,1331] [1,42,768,8008,52350,221940,608672,1039032,1000545,414050] (by decide +kernel)
theorem pathOk1 : path1.Valid curve1 6 := by unfold Path.Valid; decide +kernel
end
end Sun369.Cert

/- System -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Finset
variable (p : Data) (r : Path) (X : Vec (ℝ → ℝ))
def dot (l : Vec Q) (t : ℝ) := ∑ j, p.fn (l j) t * X j t
def cdot (l : Vec Q) (t : ℝ) := ∑ j, r.conn p l j t⁻¹ * X j t
def flux1 (t : ℝ) := Real.sqrt (p.fn p.B t) * dot p X (r.A 0) t
def total (a : ℕ) (t : ℝ) := ∑ j, wt a j * X j t

structure System (b : ℝ) : Prop where
  pos : 0 < b
  lim : ∀ j, Tendsto (X j) atTop (𝓝 (unit0 j))
  d : ∀ t ≥ b, ∀ j, HasDerivAt (X j) (dot p X (r.A j) t/t) t

variable {p r X} {a : ℕ} {b t : ℝ}
lemma dotD (s : System p r X b) (ht : b ≤ t) (l : Vec Q) :
    HasDerivAt (dot p X l) (cdot p r X l t/t) t := by
  have h := s.pos.trans_le ht
  have e : cdot p r X l t/t = ∑ j,
      (p.dv (l j) t⁻¹ * (-1/t^2)*X j t + p.fn (l j) t*(dot p X (r.A j) t/t)) := by
    unfold cdot Path.conn dot
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul,
      Finset.mul_sum,Finset.sum_div,sub_div]
    rw [sum_comm (f := fun j k => p.ev (l k) t⁻¹*p.ev (r.A k j) t⁻¹*X j t/t)]
    rw [add_comm]
    unfold Data.fn
    rw [sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    · apply sum_congr rfl
      intro j _
      ring
  rw [e]
  exact HasDerivAt.fun_sum fun j _ => (p.dfn (l j) h).mul (s.d t ht j)

lemma dotLim (s : System p r X b) (l : Vec Q) :
    Tendsto (dot p X l) atTop (𝓝 (p.ev (l 0) 0)) := by
  have e := tendsto_finsetSum (f := fun j t => p.fn (l j) t * X j t)
    (a := fun j => p.ev (l j) 0 * unit0 j) univ (fun j _ => (p.lim (l j)).mul (s.lim j))
  simpa [unit0] using! e

lemma dotE (X : Vec (ℝ → ℝ)) (t : ℝ) : (∑ j, unit0 j * X j t) = X 0 t := by
  simp [unit0]

lemma combine (h : r.Valid p a) (X : Vec (ℝ → ℝ)) (ht : 0 < t) :
    dot p X r.N t + p.fn r.L t * X 0 t - p.fn r.K t * dot p X (r.A 0) t = total X a t ∧
    2*(p.fn r.I t*cdot p r X r.N t)+t⁻¹*p.dv r.I t⁻¹*dot p X r.N t = 0 ∧
    2*(p.fn p.B t*cdot p r X (r.A 0) t - dot p X r.T t - 2*(p.fn p.V t * X 0 t)) -
      t⁻¹*p.dv p.B t⁻¹*dot p X (r.A 0) t = 0 ∧
    cdot p r X r.T t = 2*(p.fn p.V t * dot p X (r.A 0) t) := by
  have z := Path.equations h (inv_pos.mpr ht).le
  rw [← dotE X t]
  unfold dot cdot total Data.fn
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine ⟨sum_congr rfl ?_,sum_eq_zero ?_,sum_eq_zero ?_,sum_congr rfl ?_⟩
  · intro j _
    linear_combination X j t * (z j).1
  · intro j _
    linear_combination X j t * (z j).2.1
  · intro j _
    linear_combination X j t * (z j).2.2.1
  · intro j _
    linear_combination X j t * (z j).2.2.2

variable {i : Bool} (g : p.Valid i) (h : r.Valid p a) (s : System p r X b)
include g h s

lemma normal : dot p X r.N b = 0 := by
  obtain ⟨ip,ii,_,_,nn,_⟩ := Path.basic h
  have dd := g.init
  simp only [Data.sanity,Bool.and_eq_true] at dd
  have hd := dd.1.1.1.1.1.1.1.1
  have e : p.ev r.I 0 = 1 := by simpa [Data.ev] using Q.initial hd ii
  have n : p.ev (r.N 0) 0 = 0 := by simpa [Data.ev] using Q.initial hd nn
  apply normal_zero (i := p.fn r.I) (l := 1) one_ne_zero
    (by rw [← n]; exact dotLim s r.N) (by rw [← e]; exact p.lim r.I)
  intro t ht
  have hp := s.pos.trans_le ht
  refine ⟨(Q.pos ip p.D (inv_pos.mpr hp).le).ne',_,_,dotD s ht r.N,p.dfn r.I hp,?_⟩
  have eq := (combine h X hp).2.1
  field_simp at eq ⊢
  grind only

lemma restrict : Restriction p.W (p.fn p.V) (X 0) (flux1 p r X) (dot p X r.T) b := by
  obtain ⟨_,_,_,ss,_,tt⟩ := Path.basic h
  have dd := g.init
  simp only [Data.sanity,Bool.and_eq_true] at dd
  have hd := dd.1.1.1.1.1.1.1.1
  have e : p.ev (r.A 0 0) 0 = 0 := by simpa [Data.ev] using Q.initial hd ss
  have n : p.ev (r.T 0) 0 = 0 := by simpa [Data.ev] using Q.initial hd tt
  refine ⟨fun t ht => Real.sqrt_pos.mpr (Data.ps g (s.pos.trans_le ht)).1,?_,
    by simpa [unit0] using s.lim 0,?_,by rw [← n]; exact dotLim s r.T⟩
  · intro t ht
    have hp := s.pos.trans_le ht
    have hb : 0 < p.fn p.B t := (Data.validPos g (inv_pos.mpr hp).le).1
    have hr := Real.sqrt_pos.mpr hb
    obtain ⟨_,_,eq,eq'⟩ := combine h X hp
    refine ⟨?_,?_,?_⟩
    · convert! s.d t ht 0 using 1
      rw [Data.Wfactor p hp,flux1]
      field_simp
    · convert! ((p.dfn p.B hp).sqrt hb.ne').mul (dotD s ht (r.A 0)) using 1
      rw [Data.Wfactor p hp]
      field_simp at eq ⊢
      simp only [one_div] at eq ⊢
      have es := Real.sq_sqrt hb.le
      grind only
    · convert! dotD s ht r.T using 1
      rw [Data.Wfactor p hp,flux1,eq']
      field_simp
  · simpa only [e,mul_zero] using! (p.lim p.B).sqrt.mul (dotLim s (r.A 0))
end Cert
end
end Sun369

/- EndCore -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
variable {p : Data} {r : Path} {a : ℕ} {i : Bool} {b t : ℝ} {X : Vec (ℝ → ℝ)}

lemma pathValue (g : p.Valid i) (h : r.Valid p a) (s : System p r X b)
    (hj : p.fn p.J0 b = 0) (hc : p.fn r.L b - 2*p.fn r.K b*p.fn p.H b = 0) :
    total X a b = (p.fn r.K b * (if i then Real.sqrt 6 else Real.sqrt 2) /
      Real.sqrt (p.fn p.B b))/Real.pi := by
  have hb := s.pos
  have hw := Real.sqrt_pos.mpr (show 0 < p.fn p.B b from (Data.validPos g (inv_pos.mpr hb).le).1)
  have he := Data.evaluate g hb hj (restrict g h s) (L := p.fn r.L b) (M := -p.fn r.K b * b)
    (by unfold Data.Hp; field_simp; linarith)
  rw [← (combine h X hb).1,normal g h s,zero_add]
  rw [flux1,Data.Wfactor p hb] at he
  convert he using 1 <;> field_simp; ring

def fc (n : ℕ) := F.ofP (P.num n)
def subAt (a : F) (d : P) := a.a + a.b*d
def remOK (g d : P) (a : F) (q : J) := (subAt a d - g*q.p).ok
def rootOK (p : Data) (g d : P) (q : J) :=
  d.positive && (p.D.j.p-d*d-g*q.p).ok

lemma setRoot {x : ℝ} {g d : P} {q : J} (hg : g.val x = 0)
    (h : rootOK p g d q = true) (hx : 0 ≤ x) : p.rad x = d.val x := by
  simp only [rootOK,Bool.and_eq_true] at h
  have e := P.eq h.2 x
  change p.D.j.val x - d.val x*d.val x = g.val x*q.val x at e
  rw [hg,zero_mul,← sq,sub_eq_zero] at e
  rw [Data.rad,e,Real.sqrt_sq (P.positive_val h.1 hx).le]

lemma setVal {x : ℝ} {g d : P} {q : J} {f : F}
    (hg : g.val x = 0) (hd : p.rad x = d.val x)
    (h : remOK g d f q = true) : f.val x (p.rad x) = 0 := by
  have e := P.eq h x
  change f.a.val x + f.b.val x*d.val x = g.val x*q.val x at e
  rw [F.val,hd,e,hg,zero_mul,zero_div]

structure EndCheck (p : Data) (r : Path) (g d : P) (m n z u v w : ℕ) : Prop where
  root : ∃ q, rootOK p g d q = true
  atJ : ∃ q, remOK g d p.J0.f q = true
  atC : ∃ q, remOK g d (F.mul p.D.j.p (fc n) r.c.f - fc m) q = true
  atZ : ∃ q, remOK g d (F.mul p.D.j.p (fc z) r.z.f - 1) q = true
  atL : ∃ q, remOK g d (r.L.f - F.mul p.D.j.p (F.mul p.D.j.p 2 r.K.f) p.H.f) q = true
  atB : ∃ q, remOK g d (F.mul p.D.j.p (F.mul p.D.j.p (fc u) (F.ofP P.v))
    (F.mul p.D.j.p r.K.f r.K.f) -
    F.mul p.D.j.p (fc v + F.mul p.D.j.p (fc w) (F.ofP P.v)) p.B.f) q = true

lemma fc_val (n : ℕ) (x s : ℝ) : (fc n).val x s = n := F.num n x s

lemma endpoint {g d : P} {m n z u v w : ℕ} (h : EndCheck p r g d m n z u v w)
    (hb : 0 < b) (hg : g.val b⁻¹ = 0) :
    p.fn p.J0 b = 0 ∧ n*p.fn r.c b = m ∧ z*p.fn r.z b = 1 ∧
    p.fn r.L b - 2*p.fn r.K b*p.fn p.H b = 0 ∧
    (u:ℝ) * p.fn r.K b ^ 2 = (v*b + w)*p.fn p.B b := by
  have hx := (inv_pos.mpr hb).le
  obtain ⟨⟨_,h0⟩,⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,⟨_,h4⟩,⟨_,h5⟩⟩ := h
  have hd := setRoot hg h0 hx
  have a2 := setVal hg hd h2
  have a3 := setVal hg hd h3
  have a4 := setVal hg hd h4
  have a5 := setVal hg hd h5
  simp only [F.sub _ _ hx,F.add _ _ hx,p.mul hx,F.var,fc_val,F.one,F.two] at a2 a3 a4 a5
  refine ⟨setVal hg hd h1,sub_eq_zero.mp a2,sub_eq_zero.mp a3,a4,?_⟩
  change (u:ℝ)*b⁻¹*(p.fn r.K b*p.fn r.K b) - ((v:ℝ)+w*b⁻¹)*p.fn p.B b = 0 at a5
  field_simp at a5
  nlinarith

lemma value_sq (g : p.Valid i) (h : r.Valid p a) (s : System p r X b)
    (hj : p.fn p.J0 b = 0) (hc : p.fn r.L b - 2*p.fn r.K b*p.fn p.H b = 0)
    {y : ℝ} (hy : 0 < y)
    (he : (if i then (6:ℝ) else 2) * p.fn r.K b ^ 2 = y^2 * p.fn p.B b) :
    total X a b = y/Real.pi := by
  rw [pathValue g h s hj hc]
  have hb : 0 < p.fn p.B b := (Data.validPos g (inv_pos.mpr s.pos).le).1
  have hk : 0 < p.fn r.K b := Q.pos (Path.basic h).2.2.1 p.D (inv_pos.mpr s.pos).le
  congr 1
  rw [div_eq_iff (Real.sqrt_pos.mpr hb).ne']
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] at he ⊢ <;>
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp <;>
    rw [mul_pow,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by norm_num),mul_comm] <;> exact he
end Cert
end
end Sun369

/- Ends -/
namespace Sun369.Cert
noncomputable section

def g0 := J.poly [1,19,87,-43]
def d0 := J.poly [1,90,3625,86040,1332500,14066568,102478360,508564800,1644610411,3127806918,2655027775]
theorem end0 : EndCheck curve0 path0 g0.p d0.p 1 2 20 10 9 117 :=
  ⟨⟨J.poly [0,0,0,0,0,0,0,0,-4,-356,-13568,-289568,-3787880,-31068360,-155132960,-421219200,-408861300,284010700],by decide +kernel⟩,
   ⟨J.poly [1,35,375,1285],by decide +kernel⟩,
   ⟨J.poly [-1],by decide +kernel⟩,
   ⟨J.poly [-1,-5],by decide +kernel⟩,
   ⟨J.poly [25,4025,303270,14218170,464973650,11264954950,209498049950,3056436942850,35429234120340,328259749100760,2431403395593970,14316293656044590,66186017639142750,235174651695377850,620077192785563850,1142829422827075350,1314023670646042275,709360828374027375],by decide +kernel⟩,
   ⟨J.poly [-225,-16785,-554940,-10657260,-130749030,-1060119990,-5665442940,-19194419340,-37347588225,-31828226625],by decide +kernel⟩⟩

def g1 := J.poly [1,6,-1]
def d1 := J.poly [1,40,700,7040,44940,189728,534950,991840,1154051,758808,213390]
theorem end1 : EndCheck curve1 path1 g1.p d1.p 3 4 324 750 13824 84672 :=
  ⟨⟨J.poly [0,0,0,0,0,0,0,0,-4,-168,-3036,-30912,-194904,-786480,-2020520,-3153600,-2628900,-729000,202500],by decide +kernel⟩,
   ⟨J.poly [1,18,110,270,225],by decide +kernel⟩,
   ⟨J.poly [-3,-38,-174,-354,-263],by decide +kernel⟩,
   ⟨J.poly [-1,-36,-553,-4402,-18715,-41152,-43515,-17194],by decide +kernel⟩,
   ⟨J.poly [25,2925,162130,5676110,141126560,2655707160,39352943850,471628814050,4658645442685,38453926700585,267961299574460,1588298164755360,8052027071348760,35046694292309560,131276218360211380,423624041448878180,1177437715151062595,2814475749384725775,5768665197995944970,10091617791118514350,14967479281345853400,18645576227446661520,19257772362681440610,16193959482551729850,10802080811737851975,5496846572842090875,2003359473731802600,465317321016838500,51695498712690000],by decide +kernel⟩,
   ⟨J.poly [-345600,-17906400,-424742400,-6111396000,-59586796800,-416618985600,-2156285577600,-8408118254400,-24895696982400,-55950197407200,-94580031542400,-117901512640800,-104636711088000,-62212246430400,-22101025996800,-3541160851200],by decide +kernel⟩⟩
end
end Sun369.Cert

/- Values -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
def rootArg : ℝ := 145+30*Real.sqrt 6
def alpha : ℝ := Real.rpow rootArg (1/3)
def beta : ℝ := Real.rpow rootArg (1/6)
def b0 : ℝ := (2*(alpha+25/alpha)-19)/3
def b1 : ℝ := Real.sqrt 10 - 3
def y0 : ℝ := Real.sqrt 30/5*((5+alpha)/beta)
def y1 : ℝ := 24/25*Real.sqrt (375+120*Real.sqrt 10)

lemma argpos : 0 < rootArg := by unfold rootArg; positivity
lemma apos : 0 < alpha := Real.rpow_pos_of_pos argpos _
lemma betapos : 0 < beta := Real.rpow_pos_of_pos argpos _
lemma alpha3 : alpha^3 = rootArg := by
  change (rootArg ^ ((1:ℝ)/3))^3 = _
  rw [← Real.rpow_mul_natCast argpos.le]
  norm_num
lemma beta2 : beta^2 = alpha := by
  change (rootArg ^ ((1:ℝ)/6))^2 = rootArg ^ ((1:ℝ)/3)
  rw [← Real.rpow_mul_natCast argpos.le]
  norm_num
lemma b0pos : 0 < b0 := by
  have ha := apos
  unfold b0
  field_simp
  nlinarith [sq_nonneg (alpha-5)]
lemma b1pos : 0 < b1 := by
  unfold b1
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num),Real.sqrt_nonneg 10]

lemma root0 : g0.p.val b0⁻¹ = 0 := by
  have v : (25/alpha)^3 = 145-30*Real.sqrt 6 := by
    rw [div_pow,alpha3,div_eq_iff argpos.ne',rootArg]
    linear_combination 900*Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have z : (alpha+25/alpha)^3-75*(alpha+25/alpha)-290 = 0 := by
    have e : alpha*(25/alpha) = 25 := by field_simp [apos.ne']
    have a := alpha3
    unfold rootArg at a
    linear_combination a + v + 3*(alpha+25/alpha)*e
  have u : b0^3+19*b0^2+87*b0-43 = 0 := by
    unfold b0
    linear_combination 8/27*z
  change ((1:ℕ):ℝ)+b0⁻¹*(((19:ℕ):ℝ)+b0⁻¹*(((87:ℕ):ℝ)+b0⁻¹*
    (-((42+1:ℕ):ℝ)+b0⁻¹*((0:ℕ):ℝ)))) = 0
  push_cast
  field_simp [b0pos.ne']
  linear_combination b0*u

lemma root1 : g1.p.val b1⁻¹ = 0 := by
  change ((1:ℕ):ℝ)+b1⁻¹*(((6:ℕ):ℝ)+b1⁻¹*(-((0+1:ℕ):ℝ)+b1⁻¹*((0:ℕ):ℝ))) = 0
  push_cast
  field_simp [b1pos.ne']
  unfold b1
  linear_combination (Real.sqrt 10-3)*Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)

lemma y0sq : 5*y0^2 = 9*b0+117 := by
  have := apos
  unfold y0 b0
  rw [mul_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num),beta2]
  field_simp
  ring
lemma y1sq : 125*y1^2 = 13824*b1+84672 := by
  unfold y1 b1
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

lemma spec0 : curve0.fn path0.c b0 = 1/2 ∧ curve0.fn path0.z b0 = 1/20 := by
  obtain ⟨_,h,k,_⟩ := endpoint end0 b0pos root0
  norm_num at h k
  constructor <;> linarith only [h,k]
lemma spec1 : curve1.fn path1.c b1 = 3/4 ∧ curve1.fn path1.z b1 = 1/324 := by
  obtain ⟨_,h,k,_⟩ := endpoint end1 b1pos root1
  norm_num at h k
  constructor <;> linarith only [h,k]

lemma value0 {X : Vec (ℝ → ℝ)} (s : System curve0 path0 X b0) :
    total X 4 b0 = Real.sqrt 30/(5*Real.pi)*((5+alpha)/beta) := by
  obtain ⟨hj,_,_,hc,he⟩ := endpoint end0 b0pos root0
  have hp : 0 < y0 := by
    have := apos
    have := betapos
    unfold y0
    positivity
  rw [value_sq valid0 pathOk0 s hj hc hp ?_,y0]
  · ring
  · norm_num at he ⊢
    linear_combination he/5 - curve0.fn curve0.B b0/5 * y0sq

lemma value1 {X : Vec (ℝ → ℝ)} (s : System curve1 path1 X b1) :
    total X 6 b1 = 24/(25*Real.pi)*Real.sqrt (375+120*Real.sqrt 10) := by
  obtain ⟨hj,_,_,hc,he⟩ := endpoint end1 b1pos root1
  have hp : 0 < y1 := by unfold y1; positivity
  rw [value_sq valid1 pathOk1 s hj hc hp ?_,y1]
  · ring
  · norm_num at he ⊢
    linear_combination he/125 - curve1.fn curve1.B b1/125 * y1sq
end Cert
end
end Sun369

/- GeoCert -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

def ca {R : Type} [CommRing R] (c z : R) := -3*c+27*c*z
def cb {R : Type} [CommRing R] (c : R) := 3*c^2
def cc {R : Type} [CommRing R] (c : R) := -c^3
def ra {R : Type} [CommRing R] (a b : R) := 2*b-a^2
def rb {R : Type} [CommRing R] (a b d : R) := b^2-2*a*d
def rc {R : Type} [CommRing R] (d : R) := -d^2
def ga {R : Type} [CommRing R] (c z : R) := ra (ra (ca c z) (cb c)) (rb (ca c z) (cb c) (cc c))
def gb {R : Type} [CommRing R] (c z : R) :=
  rb (ra (ca c z) (cb c)) (rb (ca c z) (cb c) (cc c)) (rc (cc c))
def gc {R : Type} [CommRing R] (c : R) := rc (rc (cc c))

structure Region (c z : ℝ) : Prop where
  c0 : 0 ≤ c
  c1 : c < 1
  z0 : 0 ≤ z
  z1 : 18*z < 1
  shrink : |ga c z| + |gb c z| + |gc c| < 1

namespace Cert
structure Bounds where
  c : Q
  z : Q
  u : Q
  v : Q
  b : Q
  l : Q
  r : Q

def fpow (D : P) (f : F) : ℕ → F
 | 0 => 1
 | n+1 => F.mul D (fpow D f n) f

lemma fpow_val (p : Data) {x : ℝ} (hx : 0 ≤ x) (f : F) (n : ℕ) :
    (fpow p.D.j.p f n).val x (p.rad x) = f.val x (p.rad x)^n := by
  induction n with
  | zero => rw [fpow,F.one,pow_zero]
  | succ n ih => rw [fpow,p.mul hx,ih,pow_succ]

namespace Bounds
def Valid (o : Bounds) (p : Data) (r : Path) (n : ℕ) : Prop :=
  let M := F.mul p.D.j.p
  let x := F.ofP P.v
  let P := fpow p.D.j.p
  let c := r.c.f
  let z := r.z.f
  let a0 := M (-3) c + M (M 27 c) z
  let b0 := M 3 (P c 2)
  let d0 := -P c 3
  let a1 := M 2 b0 - P a0 2
  let b1 := P b0 2 - M (M 2 a0) d0
  let d1 := -P d0 2
  let a2 := M 2 b1 - P a1 2
  let b2 := P b1 2 - M (M 2 a1) d1
  let d2 := -P d1 2
  (o.c.good && o.z.good && o.u.good && o.v.good && o.b.good && o.l.good && o.r.good &&
   (c-M x o.c.f).ok && (z-M (P x n) o.z.f).ok && (1-c-o.u.f).ok &&
   (1-M 18 z-o.v.f).ok && (b2-M (P x 8) o.b.f).ok &&
   (1+a2-b2+d2-o.l.f).ok && (1-a2-b2+d2-o.r.f).ok) = true

lemma n27 (x s : ℝ) : (27 : F).val x s = 27 := by simpa using F.num 27 x s
lemma n18 (x s : ℝ) : (18 : F).val x s = 18 := by simpa using F.num 18 x s
variable {o : Bounds} {p : Data} {r : Path} {n : ℕ}

lemma unpack (h : o.Valid p r n) {x : ℝ} (hx : 0 ≤ x) :
    p.ev r.c x = x*p.ev o.c x ∧ 0 < p.ev o.c x ∧
    p.ev r.z x = x^n*p.ev o.z x ∧ 0 < p.ev o.z x ∧ Region (p.ev r.c x) (p.ev r.z x) := by
  simp only [Valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hz⟩,hu⟩,hv⟩,hb⟩,hl⟩,hr⟩,ac⟩,az⟩,au⟩,av⟩,ab⟩,al⟩,ar⟩ := h
  have c := F.zero ac x (p.rad x)
  have z := F.zero az x (p.rad x)
  have u := F.zero au x (p.rad x)
  have v := F.zero av x (p.rad x)
  have b := F.zero ab x (p.rad x)
  have l := F.zero al x (p.rad x)
  have d := F.zero ar x (p.rad x)
  simp only [F.neg,F.add _ _ hx,F.sub _ _ hx,p.mul hx,fpow_val p hx,F.var,F.one,F.two,F.n3,
    n27,n18,sub_eq_zero] at c z u v b l d
  have cp := Q.pos hc p.D hx
  have zp := Q.pos hz p.D hx
  refine ⟨c,cp,z,zp,mul_nonneg hx cp.le |>.trans_eq c.symm,
    sub_pos.mp ((Q.pos hu p.D hx).trans_eq u.symm),?_,?_,?_⟩
  · exact (mul_nonneg (pow_nonneg hx n) zp.le).trans_eq z.symm
  · exact sub_pos.mp (show 0 < 1-18*r.z.f.val x (p.rad x) by rw [v]; exact Q.pos hv p.D hx)
  · have g : 0 ≤ gb (p.ev r.c x) (p.ev r.z x) :=
      (mul_nonneg (pow_nonneg hx 8) (Q.pos hb p.D hx).le).trans_eq b.symm
    have w : gc (p.ev r.c x) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    have el : 0 < 1 + ga (p.ev r.c x) (p.ev r.z x) - gb (p.ev r.c x) (p.ev r.z x) +
        gc (p.ev r.c x) := (Q.pos hl p.D hx).trans_eq l.symm
    have er : 0 < 1 - ga (p.ev r.c x) (p.ev r.z x) - gb (p.ev r.c x) (p.ev r.z x) +
        gc (p.ev r.c x) := (Q.pos hr p.D hx).trans_eq d.symm
    rw [abs_of_nonneg g,abs_of_nonpos w]
    rcases le_total 0 (ga (p.ev r.c x) (p.ev r.z x)) with a|a
    · rw [abs_of_nonneg a]; linarith only [er]
    · rw [abs_of_nonpos a]; linarith only [el]
end Bounds
end Cert
end
end Sun369

/- Geo -/
namespace Sun369.Cert
noncomputable section
def bound0 : Bounds where
  c := rat [4,72,340] [1,27,231,637] (by decide +kernel)
  z := rat [1,27,243,729] [1,44,722,5252,14365] (by decide +kernel)
  u := rat [1,23,159,297] [1,27,231,637] (by decide +kernel)
  v := rat [1,26,236,878,1243] [1,44,722,5252,14365] (by decide +kernel)
  b := rat [196608,81002496,11286085632,871792902144,44498863325184,1637953053917184,45741349439275008,1000540372985708544,17502726367257427968,248171887129844514816,2875190588729933168640,27317581324869713264640,212792541532558880538624,1353132975183052315557888,6961979203683379725729792,28557883550379522486435840,91262129956456707612672000,219090925747281312645120000,371875004097070298726400000,398074501164645123686400000,202179348594992206848000000] [1,268,34506,2841948,168191595,7617090312,274500269316,8081229983112,197993372126121,4091834965260900,72042941421249942,1088518424689190196,14187935202757377867,160092322205491062576,1567026588061333619640,13314780050250619798704,98144931973882449866427,626344019812035048753684,3448749793834061763548502,16299230673637547450314500,65642423847079544519695641,223060474947364356438464328,631022380394296646895084036,1458855352767481381971622728,2684916331830397661090179995,3783076926446388985838807292,3832142225027019381623931786,2484450378261307739435688172,774263645280065083180300081] (by decide +kernel)
  l := rat [1,324,50886,5161188,379997961,21643802784,992495583504,37650645083424,1204940638116852,33011283443582896,782953339095370536,16217598373222684848,295396503536301176132,4757182935669144578016,68024465533924485691248,866499299063888948358240,9856141774234652687129070,100276784196816442904142552,913408288227911303682371108,7451239031406155795277353496,54416952741658442560857581070,355413622820720948992922478432,2072389603148026405509164170608,10760961024326707196919223085280,49589977515048138528800751005316,201916174646347526909587553840688,722287806579939226221952022097192,2253520378381275521677697158219312,6075789352138655313771201815174580,13987831067887181363398602579252768,27071535351430384586940736481189648,43128834210307470338234788436898720,54930431188970073051530385397064601,53581020498467015202094055586301956,37387830417006893175324412876651974,16483125022500622081813157834514468,3404256328786761367493755974266865] [1,324,50886,5161188,379998729,21643747488,992459289360,37645529527584,1204523911628532,32987608214485936,781934250971547432,16182763682133075120,294421988395043419716,4734402646310491781088,67572813715617593046384,858820569481002226123872,9743279170388154669114606,98834072056455757223481048,897301274289063854567382564,7293750774273984498682787352,53066472196307173092756827406,345256217184881374495845388128,2005463030367028730520581065584,10375696736295119280280067442912,47661047689644099190213796054916,193573031978105865395918704015920,691423478805566307924298976352552,2157318635710850922524149013142064,5829090728554340748067710058647732,13488915541667672034596498893878816,26347189057354534124552973528752400,42600484522982440892301583918230432,55494431453524160246395459590706329,55969094504344726307159256125201412,41010508694793126190659918616159686,19423477266850210227987025566489636,4463475836574164471582877087248881] (by decide +kernel)
  r := rat [1,324,50886,5161188,379999497,21643692192,992422995216,37640413971744,1204107184746996,32963932801363888,780915130663781160,16147925753592328368,293447252468321744708,4711611243801531090912,67120727419962988655472,851128196899414459358304,9630064386007120475615214,97383760259667480788581080,881055484454463729755557412,7134098621936094535779211800,51686991852029492680172778510,334763260551182838756370954080,1935174748901278416930879084912,9961233053423408597164558330080,45512256884166401400432868319364,183797040783243305086463125292592,652502171714223145674729822389544,2022217737596620717151841575743024,5422266353889064234097682662671284,12433419729659696704746819450918432,24010812186928329775768084135666448,38252549635663741150096385772610464,48845536178078640725920358326044057,47916284422347146254820168705060868,33753485478605252863206763107667398,15098006117762800958793169061664804,3186875081074662035500883704230897] [1,324,50886,5161188,379998729,21643747488,992459289360,37645529527584,1204523911628532,32987608214485936,781934250971547432,16182763682133075120,294421988395043419716,4734402646310491781088,67572813715617593046384,858820569481002226123872,9743279170388154669114606,98834072056455757223481048,897301274289063854567382564,7293750774273984498682787352,53066472196307173092756827406,345256217184881374495845388128,2005463030367028730520581065584,10375696736295119280280067442912,47661047689644099190213796054916,193573031978105865395918704015920,691423478805566307924298976352552,2157318635710850922524149013142064,5829090728554340748067710058647732,13488915541667672034596498893878816,26347189057354534124552973528752400,42600484522982440892301583918230432,55494431453524160246395459590706329,55969094504344726307159256125201412,41010508694793126190659918616159686,19423477266850210227987025566489636,4463475836574164471582877087248881] (by decide +kernel)
theorem geo0 : bound0.Valid curve0 path0 1 := by unfold Bounds.Valid; decide +kernel
def bound1 : Bounds where
  c := rat [4,72,488,1552,2340,1352] [1,24,229,1104,2807,3528,1715] (by decide +kernel)
  z := rat [1,24,225,1040,2475,2904,1331] [1,42,768,8008,52350,221940,608672,1039032,1000545,414050] (by decide +kernel)
  u := rat [1,20,157,616,1255,1188,363] [1,24,229,1104,2807,3528,1715] (by decide +kernel)
  v := rat [1,42,768,7990,51918,217890,589952,994482,948273,390092] [1,42,768,8008,52350,221940,608672,1039032,1000545,414050] (by decide +kernel)
  b := rat [196608,37748736,3531866112,214640885760,9528655085568,329478003228672,9239418224640000,216033671365263360,4297275460932009984,73834663734576414720,1108810302214840123392,14691484957203563544576,173054541314352435167232,1823494039274383793455104,17276289294517712570548224,147795028646439937237843968,1145662507109202045325148160,8070536420447148808549171200,51788623174998702098466471936,303316670562845948577403895808,1623907935683852655889959616512,7957021968497665194192006021120,35714603504739596699471625584640,146926709311415703286772700020736,554175532965269565043590573195264,1916463329238290571776271332671488,6075188912853805326301929696657408,17644470625780000358240221041524736,46914940298108726198112964695293952,114079115676566803720152208468082688,253336565542800142271530831669886976,512912861219667504473697729223065600,944792555809955394177195583947079680,1579368009692058373560010317408239616,2388776504302808574165996849335107584,3257245902675418327111186446672199680,3986958473649583847271527283663962112,4358234422911489992847367841672331264,4228197587641987427435270100518043648,3613124515197766411554422731843829760,2694187066100135228190827667982319616,1732536156577093672679663023160819712,946420578926675658668867589690753024,430472654928979245727272244612694016,158595101352260220782086553310068736,45460788671250661569104518802571264,9510406977991417977663816002961408,1291387174536456345465876325072896,85407436971203607354233126387712] [1,240,28180,2157552,121130058,5316951312,189992596420,5682189509520,145129123335979,3214287901537056,62471962331499960,1075710722954061600,16538099703928066820,228474460407830993760,2851505778419052486200,32296151158300633589856,333214277540474567782185,3141966842182919242570320,27150974070521894832189692,215525215253335393608809808,1574740497718365464371097366,10608471798487307611185645360,65984909539964371565195305260,379395164157247657682499444912,2018382953084014465322136741003,9942566990193471832462823138496,45374337307805158171928888915280,191907462493322321327897771701440,752347594356607072366964640727992,2733944689645184837474471916514368,9207242507057333612405838268110288,28726753988128160118376867940205120,82991150584230813761231661287737275,221848414188211651412673383531484816,548235382590687110810560252469817804,1251068575645755903722210291084265360,2632804443272892659475396501595315670,5101445964811824620524808347269298800,9084495496283139940654136130004649180,14835554656934801896664182490413751280,22162208608190168431770716986351971417,30197000279523040868638712324603688480,37401183170324969085248462495895515000,41943215745068262792627136899701658144,42391674842362010003562987652337677316,38402983729490636725138725080134808160,30979983843149090813060700501781025400,22080598621933146955541342303458140000,13771097621579328950967919484377646875,7425625435329678838184168344708350000,3409050968939695394540505977490062500,1305807369064465547668123169358750000,405877843004174089934233524128906250,98312692797706154405582414531250000,17403875168167971371109655820312500,2002173540763935098001700781250000,112301400523618154535351806640625] (by decide +kernel)
  l := rat [1,288,40764,3780000,258277254,13866942240,609245432092,22523681092128,715083528164553,19799754106265088,483966436007732064,10545218280319434240,206465943414298428688,3656618054516975749632,58909002681546236820192,867415163200201695567360,11721865510436386793631732,145892469893733849143663232,1677561984446398312015488592,17869381343548670628176370816,176749771146147527239070011944,1626811502722342781275129548416,13958827342283299016652818038608,111842059438099360229027201678976,837982342307855620494047711264836,5878869568409687768980445456980992,38660906597871431839207739776850976,238561287709620721804136604926817280,1382463744701948023950742812670685040,7529383668525214244156780308159764480,38565284221035316719215692309218751392,185866446625743145558302889262617242624,843271551855269973530971158229472285166,3602890813209369997549550483689105808832,14500036935560546848740268717884604227624,54979598495804094286895844599873837595840,196422887688056706673775378825624754396324,661223203377056666433350598996079183097280,2097203613290752364929704281192500500564456,6266194634025522623096920381550891646684096,17633340051282891461549440345507742709652110,46718682212680975592321099413118581790295552,116490216596007668583873786232284022441041056,273216229988131189211351683790532865892832768,602382509248881506260346533269314339851669872,1247584900742922666025653509111884854004369920,2425112032138727436934188586825718137800144672,4420122508783152691182156970696552584708761088,7545610394840569904114158321871555965497807492,12049328417269625925381677872258291871956713600,17972877420479307202232993601370419208592867280,25000883992760028332322737122076434228588759680,32372894668392166766608747747657957206028040232,38940204080631150616716325169142434009153293440,43409970153458733178183375090698540828047741392,44730450610387568865226577891204757286353089664,42474575796426645221246821437366839988565810356,37039899958586746841805066686384703799791726592,29546535534223161989515972643898447431551288800,21461142415977811281786408333649764584602576896,14118715147186112574672246123433343953185664784,8360154204937362170829182063144135845108417536,4422604240567854769252249948285121973578148960,2071539283805468347095394594712049783548690432,849753269661101968191808750467313085667300249,301108903778409674517064894651613317735175712,90565427128178657491672681764112318717622396,22590917441072594176969783568881423872458400,4526397302082509345857307282395114842367110,695269196449553111404503791559928758224928,76026233570545652468833763107024452241884,5171797917989524371497696013312891477792,158532483238953830303795037728639994801] [1,288,40764,3780000,258278022,13867144992,609271709980,22525909588512,715222593488073,19806563009299968,484238802076925280,10554370325423746560,206729554865849800976,3663227527523229187584,59055003661130646077664,870284154949146264457728,11772415737721614467287284,146696353240163112917596800,1689164263185439192499756112,18022074394883992083348812928,178589594486047483063592096808,1647178672195544327018970823296,14166606208200318473015319171408,113800631051290908302099423959680,855080672711805471403193793149764,6017395229468474993071064622093312,39704301055455138865152621963699744,245879324118106730499030507489309696,1430323625616488644594228524894197616,7821603147111869121140413783258647552,40232801688071401279790865312521755040,194767848716780351586336468827447918592,887757364691236415330688954078550156014,3811175616918905573026091685045978082752,15414187463205905155596572197319346583080,58742383517120034259386065521348583113920,210954007154429383093934785942699886815396,713887239587350682382186824447765074799040,2276365123742892416089738839661958233807848,6838390672274143293125697986653380724996032,19349008632978052688127241231954709624833422,51548097140245937710715841743160242292678144,129251010639017231435474312797269671480515232,304860665209763294867866691931047016999667200,676008622063623652863757516167052526274577776,1408250208968572556189488807007372867485976064,2753788851512454404965811396320356606274124064,5050108350434065269766326645146752346008232448,8676234123593109741340885774774601872060364164,13947734835942646930165181118929668440272945280,20952372344937925302099778833631969859117978064,29367134042054156718921561609799098590997131904,38339644282237399435480599112308546037032644136,46532763027888765985995461073004065143213437056,52390629672361855510941731831552539587794073552,54584556102512548946415832341006278231641041024,52481043259191554068076119954466529125555176884,46417286796707482554205318346782354514396805120,37629760783834117972857908246211889911579075552,27845117271547409048585402722646052416639305728,18716889427035156744284766832077299976410218256,11363898821039382884490321445107162319697141760,6190420599880491126960560406748430819197730400,3001384971704480968847414506250176787168640000,1282561990795715197291998831534935901892265625,477203766553453738502068240082942998286100000,152217732441357448931405770638552889734437500,40786084216670857530202701070757041702500000,8927133098219774558518790826061565027343750,1532628434027864931111144487873712812500000,193533650087131006851754918374484335937500,15981413579957732977239649844470312500000,647395226039954460883550630273681640625] (by decide +kernel)
  r := rat [1,288,40764,3780000,258278790,13867347744,609297987868,22528138084896,715361658418377,19813371817963008,484511157040125792,10563521516176645632,206993117995074612496,3669834857496636043776,59200927032040388855520,873150786646806366094848,11822904460837290932691444,147498841572346656769612416,1700738667222203859234706000,18174271964904823744899730560,180421520349133579914801042984,1667432218879866704236537308800,14372901284684918496935516693328,115741531825461756803098778547840,871986307508213158744699699197508,6153990152910040696883170788658176,40729867047107261357462818823434272,253045245124338986609566085101794304,1476981569560365805388034275978526576,8105010275686216151598051398093832192,41840264990971547603578293320112586656,203288293482521977281422097875488232448,929990789402202301027431753365287941102,4007034860928423663776931454827292655040,16264321159498265113856514262024897547304,62196912918839639633841215339434996042944,224096971755217361133974952879691154338980,760702181154413632123335459115370485671360,2432457981012086632510035759792208103321064,7325405187428666984168808213596510171751360,20770157650364468835206295631651463030141070,55423981054426827529181919517226052295030272,139121361170941662662502946892093609563838624,328303271050484764372111672811184213439231488,727856089245689641922211580994258476377831792,1514823834107996865789133314177433117921067520,2956873844362954263896795920991217509820381984,5407686979040992919961558670942121356030582272,9255368774808338878916344204082593325090396292,14805056482186149463219834953193738530453373056,22101386161173967736149584462407584937760089040,30739769940426542927839407127526073992426658432,39759519007372776234946171288053523231043560488,47722738263620746963498353692253719351708161152,53029648062816814737778270299582920845198122448,54406253329332960120128545501521188949645368448,51378515685595809364982377167722278572747419316,44503242591329673537397857990769584925522444288,35214762637271624467088263304667799081544565216,25336619433153858202612627298969001027443976192,16485013118972961176551901458625316025369726736,9637073460005550540831939009995236078706703360,5023084055376141462992950430134621831965167712,2312655398155615672497557166174969185449293824,929751509213294358945101630337596845883341209,321689838406695874982038772804895571816543776,94007315398001178491856748183743093414378620,22625203294862540590935993573467533438185120,4328526972045929440767976863339645020509830,624182007145182241782910523731814894534688,62133275803442875206760441584767326471644,3600100665405914877125201930908370868000,76942242898843172778621183769016192433] [1,288,40764,3780000,258278022,13867144992,609271709980,22525909588512,715222593488073,19806563009299968,484238802076925280,10554370325423746560,206729554865849800976,3663227527523229187584,59055003661130646077664,870284154949146264457728,11772415737721614467287284,146696353240163112917596800,1689164263185439192499756112,18022074394883992083348812928,178589594486047483063592096808,1647178672195544327018970823296,14166606208200318473015319171408,113800631051290908302099423959680,855080672711805471403193793149764,6017395229468474993071064622093312,39704301055455138865152621963699744,245879324118106730499030507489309696,1430323625616488644594228524894197616,7821603147111869121140413783258647552,40232801688071401279790865312521755040,194767848716780351586336468827447918592,887757364691236415330688954078550156014,3811175616918905573026091685045978082752,15414187463205905155596572197319346583080,58742383517120034259386065521348583113920,210954007154429383093934785942699886815396,713887239587350682382186824447765074799040,2276365123742892416089738839661958233807848,6838390672274143293125697986653380724996032,19349008632978052688127241231954709624833422,51548097140245937710715841743160242292678144,129251010639017231435474312797269671480515232,304860665209763294867866691931047016999667200,676008622063623652863757516167052526274577776,1408250208968572556189488807007372867485976064,2753788851512454404965811396320356606274124064,5050108350434065269766326645146752346008232448,8676234123593109741340885774774601872060364164,13947734835942646930165181118929668440272945280,20952372344937925302099778833631969859117978064,29367134042054156718921561609799098590997131904,38339644282237399435480599112308546037032644136,46532763027888765985995461073004065143213437056,52390629672361855510941731831552539587794073552,54584556102512548946415832341006278231641041024,52481043259191554068076119954466529125555176884,46417286796707482554205318346782354514396805120,37629760783834117972857908246211889911579075552,27845117271547409048585402722646052416639305728,18716889427035156744284766832077299976410218256,11363898821039382884490321445107162319697141760,6190420599880491126960560406748430819197730400,3001384971704480968847414506250176787168640000,1282561990795715197291998831534935901892265625,477203766553453738502068240082942998286100000,152217732441357448931405770638552889734437500,40786084216670857530202701070757041702500000,8927133098219774558518790826061565027343750,1532628434027864931111144487873712812500000,193533650087131006851754918374484335937500,15981413579957732977239649844470312500000,647395226039954460883550630273681640625] (by decide +kernel)
theorem geo1 : bound1.Valid curve1 path1 3 := by unfold Bounds.Valid; decide +kernel
end
end Sun369.Cert

/- Coeff -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open Finset
def coef (j k : ℕ) : ℝ :=
  ((2*(j+k)).factorial:ℝ)*((j+3*k).factorial:ℝ) /
  (4^(j+k)*((j+k).factorial:ℝ)^2*(j.factorial:ℝ)*(k.factorial:ℝ)^3)
def term (c z : ℝ) (j k : ℕ) := coef j k * c^j * (-c*z)^k

lemma cj (j k : ℕ) : 2*((j:ℝ)+1)*(j+k+1)*coef (j+1) k =
    (2*(j+k)+1)*(j+3*k+1)*coef j k := by
  unfold coef
  rw [show j+1+k=j+k+1 by omega,show j+1+3*k=j+3*k+1 by omega,
      show 2*(j+k+1)=2*(j+k)+1+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,pow_succ]
  field_simp
  ring

lemma ck (j k : ℕ) : ((k:ℝ)+1)^3 * coef j (k+1) =
    (j+1)*(j+3*k+3)*(j+3*k+2)*coef (j+1) k := by
  unfold coef
  rw [show j+(k+1)=j+1+k by omega, show j+3*(k+1) = j+1+3*k+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

abbrev Weight := ℝ → ℝ → ℝ
def row (c z : ℝ) (n : ℕ) (P : Weight) :=
  ∑ k ∈ range (n+1),term c z (n-k) k * P (n-k : ℕ) k
def lhsA (P : Weight) : Weight := fun j k => 2*j*(j+k)*P j k
def lhsB (P : Weight) : Weight := fun j k => 2*(j^2-2*j*k+6*k^2)*P j k
def off (P : Weight) : Weight := fun j k => 36*j*(j+3*k+1)*P (j-1) (k+1)
def rhsA (P : Weight) : Weight := fun j k => (2*(j+k)+1)*(j+3*k+1)*P (j+1) k
def rhsB (P : Weight) : Weight := fun j k => (2*(j+k)+1)*(j+1)*P (j+1) k
def frac (P : Weight) : Weight := fun j k => 36*k^3/(j+3*k)*P j k
variable (c z : ℝ)

lemma off_eq (n : ℕ) (P : Weight) : z * row c z n (off P) = -row c z n (frac P) := by
  unfold row
  rw [sum_range_succ,sum_range_succ' (f := fun k =>
    term c z (n-k) k * frac P (n-k : ℕ) k),Nat.sub_self]
  simp only [off,frac,Nat.cast_zero,zero_mul,mul_zero,zero_pow (by decide : 3 ≠ 0),
    zero_div,add_zero,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  let j := n-(k+1)
  rw [show n-k=j+1 by dsimp [j]; omega]
  change _ = -(term c z j (k+1)*_)
  simp only [term,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,pow_succ]
  have hp : 0 < (j:ℝ)+3*((k:ℝ)+1) := by positivity
  have e := ck j k
  field_simp
  grind only

lemma row_step (P Q : Weight) (h0 : ∀ k, P 0 k = 0)
    (h : ∀ j k : ℕ, term c z (j+1) k * P (j+1) k = c*(term c z j k * Q j k))
    (n : ℕ) : row c z (n+1) P = c * row c z n Q := by
  unfold row
  rw [sum_range_succ,Nat.sub_self,Nat.cast_zero,h0,mul_zero,add_zero,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hk)),Nat.cast_succ]
  exact h _ _

lemma rowA (n : ℕ) (P : Weight) : row c z (n+1) (lhsA P) = c * row c z n (rhsA P) := by
  apply row_step _ _ _ _ (by simp [lhsA])
  intro j k
  simp only [term,lhsA,rhsA,pow_succ]
  linear_combination c^j*c*(-c*z)^k*P (j+1) k*cj j k

lemma relB (j k : ℕ) :
    (2*(((j:ℝ)+1)^2-2*(j+1)*k+6*k^2)-36*k^3/(j+1+3*k))*coef (j+1) k =
    (2*(j+k)+1)*(j+1)*coef j k := by
  have hp : 0 < (j:ℝ)+1+3*k := by positivity
  field_simp
  linear_combination ((j:ℝ)+1)*cj j k

lemma rowB (n : ℕ) (P : Weight) : row c z (n+1) (lhsB P) + z*row c z (n+1) (off P) =
    c * row c z n (rhsB P) := by
  rw [off_eq,← sub_eq_add_neg]
  have e : row c z (n+1) (lhsB P) - row c z (n+1) (frac P) =
      row c z (n+1) (fun j k => lhsB P j k - frac P j k) := by
    simp only [row,mul_sub,sum_sub_distrib]
  rw [e]
  apply row_step
  · intro k
    unfold lhsB frac
    by_cases hk : k = 0
    · simp [hk]
    · field_simp
      ring
  · intro j k
    simp only [term,lhsB,frac,rhsB,pow_succ]
    linear_combination c^j*c*(-c*z)^k*P (j+1) k*relB j k

end Horn
end
end Sun369

/- Relations -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
structure Mom (R : Type) where
  f : R
  e : R
  d : R
  m : R
  u : R
  v : R
  y : R
  w : R

variable {R : Type} [CommRing R] (c z : R) (x : Mom R)

def det := 12*(2-c+18*c*z-c^2)
def g := 8*c-2
def h := 4-108*z+2*c
def k := 2+36*z-2*c
def al := 12*g c+6*c*h c z
def be := (2-2*c)*h c z-k c z*g c
def r0 := c*(5*x.d+3*x.e+x.f)+g c*x.m
def r1 := c*(2*x.d+3*x.e+x.f)-36*z*x.e+h c z*x.m
def r2 := c*(x.d+3*x.m+5*x.v)
def r3 := c*(x.d+3*x.m+2*x.v)-36*z*(x.e+4*x.m+x.u)
def r4 := c*(5*x.d+4*x.e+x.f+13*x.m+5*x.u+6*x.v)
def r5 := c*(2*x.d+4*x.e+x.f+4*x.m+5*x.u)+36*z*(x.e+3*x.m)
def topU := 12*r0 c x+6*c*r1 c z x
def topV := (2-2*c)*r1 c z x-k c z*r0 c x
def topY := 12*r2 c x+6*c*r3 c z x
def topW := (2-2*c)*r5 c z x-k c z*r4 c x
def cubic := 1 + ca c z + cb c + cc c
def discr := 864*(1-4*z)*cubic c z

structure Rel : Prop where
  u : det c z * x.u = topU c z x
  v : det c z * x.v = topV c z x
  y : det c z * x.y - al c z * x.w = topY c z x
  w : det c z * x.w - be c z * x.y = topW c z x

lemma disc : det c z ^ 2 - al c z * be c z = discr c z := by
  unfold det al be k g h discr cubic ca cb cc
  ring

theorem mixed (e : Rel c z x) :
    discr c z * x.y = det c z * topY c z x + al c z * topW c z x ∧
    discr c z * x.w = det c z * topW c z x + be c z * topY c z x := by
  rw [← disc]
  constructor
  · linear_combination det c z * e.y + al c z * e.w
  · linear_combination det c z * e.w + be c z * e.y

theorem six (l o : R)
    (a0 : 2*x.m + 2*x.u = c*(5*x.d+3*x.e+x.f+8*x.m+2*x.u+6*x.v))
    (b0 : -4*x.m+2*x.u+12*x.v+z*(36*x.e+108*x.m+36*x.u) =
      c*(2*x.d+3*x.e+x.f+2*x.m+2*x.u))
    (ae : 2*l+2*x.y = c*(5*x.d+4*x.e+x.f+2*l+13*x.m+5*x.u+6*x.v+6*x.w+8*x.y))
    (beq : 2*l+12*x.w-4*x.y+z*(-36*x.e+36*l-108*x.m+108*x.y) =
      c*(2*x.d+4*x.e+x.f+2*l+4*x.m+5*x.u+2*x.y))
    (ad : 2*x.w+2*x.y = c*(x.d+3*x.m+6*o+5*x.v+8*x.w+2*x.y))
    (bd : 12*o-4*x.w+2*x.y+z*(36*x.e+144*x.m+36*x.u+108*x.w+36*x.y) =
      c*(x.d+3*x.m+2*x.v+2*x.w+2*x.y)) : Rel c z x := by
  constructor
  · unfold det topU r0 r1 g h
    linear_combination 12*a0 + 6*c*b0
  · unfold det topV r0 r1 g h k
    linear_combination (2-2*c)*b0 - (2+36*z-2*c)*a0
  · unfold det al topY r2 r3 g h
    linear_combination 12*ad + 6*c*bd
  · unfold det be topW r4 r5 g h k
    linear_combination (2-2*c)*beq - (2+36*z-2*c)*ae

end Horn
end
end Sun369

/- Series -/
namespace Sun369.Horn
noncomputable section
open PowerSeries Finset
abbrev PS := PowerSeries ℝ
def shift (u : ℝ) : PS := C u * X
variable (c z : ℝ)
def ser : Weight →+ PS where
  toFun P := mk (fun n => row c z n P)
  map_zero' := by ext; simp [coeff_mk,row]
  map_add' := by intros; ext; simp [coeff_mk,row,mul_add,sum_add_distrib]

lemma atRow (P : Weight) (n : ℕ) : coeff n (ser c z P) = row c z n P :=
  coeff_mk n (fun i => row c z i P)
lemma sA (P : Weight) : ser c z (lhsA P) = shift c * ser c z (rhsA P) := by
  ext n
  cases n with
  | zero => simp [atRow,shift,mul_assoc,coeff_C_mul,coeff_zero_X_mul,row,lhsA]
  | succ n => rw [shift,mul_assoc,coeff_C_mul,coeff_succ_X_mul,atRow,atRow,rowA]
lemma sB (P : Weight) : ser c z (lhsB P) + C z * ser c z (off P) = shift c * ser c z (rhsB P) := by
  ext n
  cases n with
  | zero => rw [map_add,coeff_C_mul,atRow,atRow,shift,mul_assoc,coeff_C_mul,coeff_zero_X_mul]; simp [row,lhsB,off]
  | succ n =>
    rw [shift,mul_assoc,map_add,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,atRow,atRow,atRow,rowB]

def tf : Weight := fun _ _ => 1
def te : Weight := fun j _ => j
def td : Weight := fun _ k => k
def tm : Weight := fun j k => j*k
def tu : Weight := fun j _ => j^2
def tv : Weight := fun _ k => k^2
def ty : Weight := fun j k => j^2*k
def tw : Weight := fun j k => j*k^2
def tl : Weight := fun j _ => j^3
def to3 : Weight := fun _ k => k^3
def family : Mom PS := ⟨ser c z tf, ser c z te, ser c z td, ser c z tm, ser c z tu, ser c z tv, ser c z ty, ser c z tw⟩
theorem relations : Rel (shift c) (C z) (family c z) := by
  have af := sA c z tf
  have bf := sB c z tf
  have lhsAf : lhsA tf = 2 • tm +2 • tu := by
    funext j k
    simp only [lhsA,tf,tm,tu,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsAf : rhsA tf = tf +3 • te +5 • td +8 • tm +2 • tu +6 • tv := by
    funext j k
    simp only [rhsA,tf,te,td,tm,tu,tv,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have lhsBf : lhsB tf = -(4 • tm) +2 • tu +12 • tv := by
    funext j k
    simp only [lhsB,tf,tm,tu,tv,Pi.add_apply,Pi.neg_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have offf : off tf = 36 • te +108 • tm +36 • tu := by
    funext j k
    simp only [off,tf,te,tm,tu,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsBf : rhsB tf = tf +3 • te +2 • td +2 • tm +2 • tu := by
    funext j k
    simp only [rhsB,tf,te,td,tm,tu,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  simp only [lhsAf,rhsAf,lhsBf,offf,rhsBf,map_add,map_neg,map_nsmul] at af bf
  simp only [nsmul_eq_mul] at af bf
  push_cast at af bf
  have ae := sA c z te
  have be := sB c z te
  have lhsAe : lhsA te = 2 • ty +2 • tl := by
    funext j k
    simp only [lhsA,te,ty,tl,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsAe : rhsA te = tf +4 • te +5 • td +13 • tm +5 • tu +6 • tv +8 • ty +6 • tw +2 • tl := by
    funext j k
    simp only [rhsA,tf,te,td,tm,tu,tv,ty,tw,tl,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have lhsBe : lhsB te = -(4 • ty) +12 • tw +2 • tl := by
    funext j k
    simp only [lhsB,te,ty,tw,tl,Pi.add_apply,Pi.neg_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have offe : off te = -(36 • te) -108 • tm +108 • ty +36 • tl := by
    funext j k
    simp only [off,te,tm,ty,tl,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsBe : rhsB te = tf +4 • te +2 • td +4 • tm +5 • tu +2 • ty +2 • tl := by
    funext j k
    simp only [rhsB,tf,te,td,tm,tu,ty,tl,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  simp only [lhsAe,rhsAe,lhsBe,offe,rhsBe,map_add,map_sub,map_neg,map_nsmul] at ae be
  simp only [nsmul_eq_mul] at ae be
  push_cast at ae be
  have ad := sA c z td
  have bd := sB c z td
  have lhsAd : lhsA td = 2 • ty +2 • tw := by
    funext j k
    simp only [lhsA,td,ty,tw,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsAd : rhsA td = td +3 • tm +5 • tv +2 • ty +8 • tw +6 • to3 := by
    funext j k
    simp only [rhsA,td,tm,tv,ty,tw,to3,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have lhsBd : lhsB td = 2 • ty -4 • tw +12 • to3 := by
    funext j k
    simp only [lhsB,td,ty,tw,to3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have offd : off td = 36 • te +144 • tm +36 • tu +36 • ty +108 • tw := by
    funext j k
    simp only [off,te,td,tm,tu,ty,tw,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  have rhsBd : rhsB td = td +3 • tm +2 • tv +2 • ty +2 • tw := by
    funext j k
    simp only [rhsB,td,tm,tv,ty,tw,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; ring
  simp only [lhsAd,rhsAd,lhsBd,offd,rhsBd,map_add,map_sub,map_nsmul] at ad bd
  simp only [nsmul_eq_mul] at ad bd
  push_cast at ad bd
  apply six _ _ _ (ser c z tl) (ser c z to3)
  · unfold family; dsimp only; linear_combination af
  · unfold family; dsimp only; linear_combination bf
  · unfold family; dsimp only; linear_combination ae
  · unfold family; dsimp only; linear_combination be
  · unfold family; dsimp only; linear_combination ad
  · unfold family; dsimp only; linear_combination bd
end
end Sun369.Horn

/- Bound -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries
abbrev Fam := ℝ → PS
abbrev Gate := ℝ → ℕ → ℝ → Prop
def box (ρ : ℝ) (N : ℕ) (f : PS) (B : ℝ) :=
  ∀ n ≤ N, ρ^n * |coeff n f| ≤ B
variable {ρ B D : ℝ} {N : ℕ} {f g : PS}

lemma box.mono (h : box ρ N f B) (e : B ≤ D) : box ρ N f D :=
  fun n hn => (h n hn).trans e

lemma box.add (h : box ρ N f B) (k : box ρ N g D) (hp : 0 ≤ ρ) :
    box ρ N (f+g) (B+D) := by
  intro n hn
  rw [map_add]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hp _)).trans
    (by rw [mul_add]; exact add_le_add (h n hn) (k n hn))
lemma box.neg (h : box ρ N f B) : box ρ N (-f) B := by
  intro n hn
  rw [map_neg,abs_neg]
  exact h n hn
lemma box.scale (h : box ρ N f B) (a : ℝ) : box ρ N (C a*f) (|a| * B) := by
  intro n hn
  rw [coeff_C_mul,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)

lemma box.power (h : box ρ N f B) (hp : 0 ≤ ρ) (d : ℕ) :
    box ρ N (X^d*f) (ρ^d * B) := by
  intro n hn
  rw [coeff_X_pow_mul']
  split_ifs with e
  · conv_lhs => lhs; rw [← Nat.add_sub_of_le e,pow_add]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ ((Nat.sub_le n d).trans hn)) (pow_nonneg hp d)
  · rw [abs_zero,mul_zero]
    have := (show 0 ≤ ρ^0*|coeff 0 f| by positivity).trans (h 0 (Nat.zero_le _))
    positivity

lemma box.reduce (h : box ρ N ((1+g)*f) D)
    (hg : ∀ T, box ρ N f T → box ρ N (g*f) (B*T))
    (hp : 0 ≤ ρ) (hb : B < 1) : box ρ N f (D/(1-B)) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (N+1))
    (fun n => ρ^n * |coeff n f|) (by simp)
  have a : box ρ N f (ρ^i * |coeff i f|) := fun j hj =>
    hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have s := (h.add (hg _ a).neg hp) i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [show (1+g)*f + -(g*f) = f by ring] at s
  apply a.mono
  rw [le_div_iff₀ (sub_pos.mpr hb)]
  linarith

structure Frame where
  point : ℝ
  rad : ℝ
  large : 1 < rad
  gate : Gate

variable {F : Frame} {u v : Fam}

def Ctrl (F : Frame) (u : Fam) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝 F.point, ∀ (N : ℕ) (M : ℝ),
    0 ≤ M → F.gate t N M → box F.rad N (u t) (A*M)
def Act (F : Frame) (u : Fam) : Prop := ∀ v : Fam, Ctrl F v → Ctrl F (u*v)

lemma Frame.pos (F : Frame) : 0 ≤ F.rad := zero_le_one.trans F.large.le

lemma Ctrl.add (h : Ctrl F u) (k : Ctrl F v) : Ctrl F (u+v) := by
  obtain ⟨a,ha,x⟩ := h
  obtain ⟨b,hb,y⟩ := k
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [x,y] with t ht kt
  intro n m hm e
  rw [add_mul]
  exact (ht n m hm e).add (kt n m hm e) F.pos
lemma Ctrl.neg (h : Ctrl F u) : Ctrl F (-u) := by
  obtain ⟨a,ha,x⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [x] with t ht
  exact fun n m hm e => (ht n m hm e).neg
lemma Ctrl.sub (h : Ctrl F u) (k : Ctrl F v) : Ctrl F (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

def scalar (c : ℝ → ℝ) : Fam := fun t => C (c t)
def indet : Fam := fun _ => X

lemma active {c : ℝ → ℝ} (h : ContinuousAt c F.point) : Act F (scalar c) := by
  rintro v ⟨a,ha,x⟩
  refine ⟨(|c F.point|+1)*a,by positivity,?_⟩
  filter_upwards [x,h.abs.eventually (gt_mem_nhds (show |c F.point| < |c F.point|+1 by linarith))]
    with t ht kt
  intro n m hm e
  exact ((ht n m hm e).scale (c t)).mono (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_of_lt kt) (mul_nonneg ha hm))
lemma actX : Act F indet := by
  rintro v ⟨a,ha,x⟩
  refine ⟨F.rad*a,mul_nonneg F.pos ha,?_⟩
  filter_upwards [x] with t ht
  intro n m hm e
  rw [mul_assoc]
  simpa using! (ht n m hm e).power F.pos 1
lemma Act.add (h : Act F u) (k : Act F v) : Act F (u+v) := by
  intro w e
  rw [add_mul]
  exact (h w e).add (k w e)
lemma Act.neg (h : Act F u) : Act F (-u) := by
  intro w e
  rw [neg_mul]
  exact (h w e).neg
lemma Act.sub (h : Act F u) (k : Act F v) : Act F (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
lemma Act.mul (h : Act F u) (k : Act F v) : Act F (u*v) := by
  intro w e
  rw [mul_assoc]
  exact h _ (k w e)
lemma Act.num (F : Frame) (n : ℕ) : Act F (n : Fam) := by
  have e : (n : Fam) = scalar (fun _ => (n:ℝ)) := by
    ext t : 1
    simp [scalar]
  rw [e]
  exact active continuousAt_const
lemma Act.numeral (F : Frame) (n : ℕ) [n.AtLeastTwo] : Act F (OfNat.ofNat n : Fam) :=
  Act.num F n
lemma Act.one (F : Frame) : Act F 1 := by simpa using Act.num F 1
lemma Act.pow (h : Act F u) (n : ℕ) : Act F (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Act.one F
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Ctrl.cancel {v : Fam} {k : ℝ} (h : Ctrl F ((1+v)*u)) (hk : k < 1)
    (e : ∀ᶠ t in 𝓝 F.point, ∀ N T, box F.rad N (u t) T →
      box F.rad N (v t*u t) (k*T)) : Ctrl F u := by
  obtain ⟨a,ha,x⟩ := h
  refine ⟨a/(1-k),div_nonneg ha (sub_nonneg.mpr hk.le),?_⟩
  filter_upwards [x,e] with t ht kt
  intro n m hm hn
  rw [div_mul_eq_mul_div]
  exact (ht n m hm hn).reduce (kt n) F.pos hk

end Horn
end
end Sun369

/- Shrink -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries
variable {F : Frame} {u : Fam} {a b d c z : ℝ → ℝ}

def lift : (ℝ → ℝ) →+* Fam where
  toFun := scalar
  map_one' := by funext; simp [scalar]
  map_zero' := by funext; simp [scalar]
  map_add' := by intros; funext; simp [scalar]
  map_mul' := by intros; funext; simp [scalar]
def polyT {R : Type} [CommRing R] (a b d t : R) := 1 + (a*t+b*t^2+d*t^3)
def cost (a b d : ℝ → ℝ) (m : ℕ) (t r : ℝ) :=
  |a t| * r^m + |b t| * r^(m*2) + |d t| * r^(m*3)

lemma cancelPoly (m : ℕ) (ha : ContinuousAt a F.point)
    (hb : ContinuousAt b F.point) (hd : ContinuousAt d F.point)
    (hc : cost a b d m F.point F.rad < 1)
    (h : Ctrl F (polyT (lift a) (lift b) (lift d) (indet^m) * u)) : Ctrl F u := by
  obtain ⟨k,hk,hl⟩ := exists_between hc
  apply Ctrl.cancel h hl
  have ce : ContinuousAt (fun t => cost a b d m t F.rad) F.point := by
    unfold cost
    fun_prop
  filter_upwards [ce.eventually (gt_mem_nhds hk)] with t ht
  intro N T ht'
  have ha' : 0 ≤ T := by
    have := F.pos
    exact (show 0 ≤ F.rad^0 * |coeff 0 (u t)| by positivity).trans (ht' 0 (Nat.zero_le _))
  have e := (((ht'.power F.pos m).scale (a t)).add
    ((ht'.power F.pos (m*2)).scale (b t)) F.pos).add
      ((ht'.power F.pos (m*3)).scale (d t)) F.pos
  apply box.mono _ (mul_le_mul_of_nonneg_right (show cost a b d m t F.rad ≤ k from le_of_lt ht) ha')
  simp only [cost,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,← pow_mul,add_mul,mul_assoc]
  exact e

lemma reflect_mul {R : Type} [CommRing R] (a b d t : R) :
    polyT a b d t * polyT a b d (-t) = polyT (ra a b) (rb a b d) (rc d) (t^2) := by
  unfold polyT ra rb rc
  ring

lemma reflect_ctrl {A B D t : Fam} (ha : Act F A) (hb : Act F B)
    (hd : Act F D) (ht : Act F t) (h : Ctrl F (polyT A B D t * u)) :
    Ctrl F (polyT (ra A B) (rb A B D) (rc D) (t^2) * u) := by
  have hr : Act F (polyT A B D (-t)) :=
    (Act.one F).add (((ha.mul ht.neg).add (hb.mul (ht.neg.pow _))).add (hd.mul (ht.neg.pow _)))
  rw [← reflect_mul,mul_comm (polyT A B D t),mul_assoc]
  exact hr _ h

lemma liftA (h : ContinuousAt a F.point) : Act F (lift a) := active h
lemma cubicCancel (ac : ContinuousAt c F.point) (az : ContinuousAt z F.point)
    (hc : cost (ga c z) (gb c z) (gc c) 4 F.point F.rad < 1)
    (h : Ctrl F (cubic (lift c*indet) (lift z) * u)) : Ctrl F u := by
  have e : cubic (lift c*indet) (lift z) =
      polyT (lift (ca c z)) (lift (cb c)) (lift (cc c)) indet := by
    simp only [cubic,polyT,ca,cb,cc,map_add,map_mul,map_neg,map_pow,map_ofNat]
    ring
  rw [e] at h
  have aa : Act F (lift (ca c z)) := liftA (by change ContinuousAt (fun t => ca (c t) (z t)) F.point; unfold ca; fun_prop)
  have ab : Act F (lift (cb c)) := liftA (by change ContinuousAt (fun t => cb (c t)) F.point; unfold cb; fun_prop)
  have ad : Act F (lift (cc c)) := liftA (by change ContinuousAt (fun t => cc (c t)) F.point; unfold cc; fun_prop)
  have h1 := reflect_ctrl aa ab ad actX h
  have h2 := reflect_ctrl ((Act.numeral F 2 |>.mul ab).sub (aa.pow 2))
    ((ab.pow 2).sub (((Act.numeral F 2).mul aa).mul ad)) (ad.pow 2).neg (actX.pow 2) h1
  apply cancelPoly (a := ga c z) (b := gb c z) (d := gc c) 4 (by change ContinuousAt (fun t => ga (c t) (z t)) F.point; unfold ga ra rb ca cb cc; fun_prop)
    (by change ContinuousAt (fun t => gb (c t) (z t)) F.point; unfold gb ra rb rc ca cb cc; fun_prop) (by change ContinuousAt (fun t => gc (c t)) F.point; unfold gc rc cc; fun_prop) hc
  simp only [ga,gb,gc,ra,rb,rc,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  rw [show indet^4 = (indet^2)^2 by ring]
  exact h2

end Horn
end
end Sun369

/- Invert -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries
variable {F : Frame} {u v : Fam} {c z : ℝ → ℝ}

lemma cancelScalar {f : ℝ → ℝ} (hf : ContinuousAt f F.point) (hne : f F.point ≠ 0)
    (h : Ctrl F (lift f * u)) : Ctrl F u := by
  obtain ⟨a,ha,k⟩ := liftA (F := F) (hf.inv₀ hne) _ h
  refine ⟨a,ha,?_⟩
  filter_upwards [k,hf.eventually_ne hne] with t ht he
  have e : (lift (fun t => (f t)⁻¹) * (lift f * u)) t = u t := by
    change C (f t)⁻¹ * (C (f t)*u t) = _
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ he,map_one,one_mul]
  rw [← e]
  exact ht

def qa (c z : ℝ → ℝ) := fun t => (18*c t*z t-c t)/2
def qb (c : ℝ → ℝ) := fun t => -c t^2/2

structure Admissible (F : Frame) (c z : ℝ → ℝ) : Prop where
  ac : ContinuousAt c F.point
  az : ContinuousAt z F.point
  region : Region (c F.point) (z F.point)
  q : cost (qa c z) (qb c) 0 1 F.point F.rad < 1
  d : cost (ga c z) (gb c z) (gc c) 4 F.point F.rad < 1

lemma chooseRad {t : ℝ} (h : Region (c t) (z t)) :
    ∃ r : ℝ, 1 < r ∧ cost (qa c z) (qb c) 0 1 t r < 1 ∧
      cost (ga c z) (gb c z) (gc c) 4 t r < 1 := by
  have ea : qa c z t ≤ 0 := by unfold qa; nlinarith [h.c0,h.z1]
  have eb : qb c t ≤ 0 := by unfold qb; nlinarith
  have eq : cost (qa c z) (qb c) 0 1 t 1 < 1 := by
    simp only [cost,one_pow,mul_one,abs_of_nonpos ea,abs_of_nonpos eb,Pi.zero_apply,abs_zero,add_zero]
    unfold qa qb
    nlinarith [h.c0,h.c1,mul_nonneg h.c0 h.z0]
  have ed : cost (ga c z) (gb c z) (gc c) 4 t 1 < 1 := by
    simp only [cost,one_pow,mul_one]
    exact h.shrink
  have a : ContinuousAt (cost (qa c z) (qb c) 0 1 t) 1 := by unfold cost; fun_prop
  have b : ContinuousAt (cost (ga c z) (gb c z) (gc c) 4 t) 1 := by unfold cost; fun_prop
  have e : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r ∧ cost (qa c z) (qb c) 0 1 t r < 1 ∧
      cost (ga c z) (gb c z) (gc c) 4 t r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin).and (((a.eventually (gt_mem_nhds eq)).and
      (b.eventually (gt_mem_nhds ed))).filter_mono nhdsWithin_le_nhds)
  exact e.exists

lemma Admissible.quad (e : Admissible F c z)
    (h : Ctrl F (det (lift c*indet) (lift z) * u)) : Ctrl F u := by
  have ac := e.ac
  have az := e.az
  apply cancelPoly (a := qa c z) (b := qb c) (d := 0) 1
    (by unfold qa; fun_prop) (by unfold qb; fun_prop) continuousAt_const e.q
  apply cancelScalar (f := fun _ => 24) continuousAt_const (by norm_num)
  have he : lift (fun _ => 24) * polyT (lift (qa c z)) (lift (qb c)) (lift 0) (indet^1)
      = det (lift c*indet) (lift z) := by
    have ha : 2*lift (qa c z) = 18*lift c*lift z - lift c := by
      rw [← map_ofNat lift 2,← map_ofNat lift 18,← map_mul,← map_mul,← map_mul,← map_sub]
      congr 1
      funext t
      change 2*((18*c t*z t-c t)/2) = 18*c t*z t-c t
      ring
    have hb : 2*lift (qb c) = -(lift c)^2 := by
      rw [← map_ofNat lift 2,← map_mul,← map_pow,← map_neg]
      congr 1
      funext t
      change 2*(-c t^2/2) = -c t^2
      ring
    change lift 24 * _ = _
    rw [map_ofNat,map_zero]
    unfold polyT det
    linear_combination 12*indet*ha + 12*indet^2*hb
  rw [← mul_assoc,he]
  exact h

lemma Admissible.cub (e : Admissible F c z)
    (h : Ctrl F (discr (lift c*indet) (lift z) * u)) : Ctrl F u := by
  apply cubicCancel e.ac e.az e.d
  have az := e.az
  apply cancelScalar (f := 864*(1-4*z))
  · change ContinuousAt (fun t => 864*(1-4*z t)) F.point
    fun_prop
  · change 864*(1-4*z F.point) ≠ 0
    nlinarith [e.region.z1]
  · rw [map_mul,map_sub,map_mul,map_ofNat,map_ofNat,map_one,← mul_assoc]
    exact h
end Horn
end
end Sun369

/- Control -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries
variable {F : Frame} {c z : ℝ → ℝ}
def fam (c z : ℝ → ℝ) : Mom Fam :=
  ⟨fun t => (family (c t) (z t)).f,fun t => (family (c t) (z t)).e,
   fun t => (family (c t) (z t)).d,fun t => (family (c t) (z t)).m,
   fun t => (family (c t) (z t)).u,fun t => (family (c t) (z t)).v,
   fun t => (family (c t) (z t)).y,fun t => (family (c t) (z t)).w⟩
lemma relFam (c z : ℝ → ℝ) : Rel (lift c*indet) (lift z) (fam c z) := by
  constructor
  · funext t; exact (relations (c t) (z t)).u
  · funext t; exact (relations (c t) (z t)).v
  · funext t; exact (relations (c t) (z t)).y
  · funext t; exact (relations (c t) (z t)).w

lemma more {x : Mom Fam} (e : Admissible F c z) (r : Rel (lift c*indet) (lift z) x)
    (hf : Ctrl F x.f) (he : Ctrl F x.e) (hd : Ctrl F x.d) (hm : Ctrl F x.m) :
    Ctrl F x.u ∧ Ctrl F x.v ∧ Ctrl F x.y ∧ Ctrl F x.w := by
  have A := (liftA e.ac).mul actX
  have B := liftA e.az
  have n := Act.numeral F
  have G : Act F (g (lift c*indet)) := ((n 8).mul A).sub (n 2)
  have H : Act F (h (lift c*indet) (lift z)) :=
    ((n 4).sub ((n 108).mul B)).add ((n 2).mul A)
  have K : Act F (k (lift c*indet) (lift z)) :=
    ((n 2).add ((n 36).mul B)).sub ((n 2).mul A)
  have L := (n 2).sub ((n 2).mul A)
  have D : Act F (det (lift c*indet) (lift z)) :=
    (n 12).mul ((((n 2).sub A).add (((n 18).mul A).mul B)).sub (A.pow 2))
  have E : Act F (al (lift c*indet) (lift z)) :=
    ((n 12).mul G).add (((n 6).mul A).mul H)
  have J : Act F (be (lift c*indet) (lift z)) := (L.mul H).sub (K.mul G)
  have a : Ctrl F (r0 (lift c*indet) x) :=
    (A _ ((((n 5) _ hd).add ((n 3) _ he)).add hf)).add (G _ hm)
  have b : Ctrl F (r1 (lift c*indet) (lift z) x) :=
    ((A _ ((((n 2) _ hd).add ((n 3) _ he)).add hf)).sub (((n 36).mul B) _ he)).add (H _ hm)
  have u : Ctrl F x.u := by
    apply e.quad
    rw [r.u]
    exact ((n 12) _ a).add (((n 6).mul A) _ b)
  have v : Ctrl F x.v := by
    apply e.quad
    rw [r.v]
    exact (L _ b).sub (K _ a)
  have o : Ctrl F (r2 (lift c*indet) x) := A _ ((hd.add ((n 3) _ hm)).add ((n 5) _ v))
  have p : Ctrl F (r3 (lift c*indet) (lift z) x) :=
    (A _ ((hd.add ((n 3) _ hm)).add ((n 2) _ v))).sub
      (((n 36).mul B) _ ((he.add ((n 4) _ hm)).add u))
  have q : Ctrl F (r4 (lift c*indet) x) :=
    A _ (((((((n 5) _ hd).add ((n 4) _ he)).add hf).add ((n 13) _ hm)).add ((n 5) _ u)).add ((n 6) _ v))
  have s : Ctrl F (r5 (lift c*indet) (lift z) x) :=
    (A _ ((((((n 2) _ hd).add ((n 4) _ he)).add hf).add ((n 4) _ hm)).add ((n 5) _ u))).add
      (((n 36).mul B) _ (he.add ((n 3) _ hm)))
  have y := ((n 12) _ o).add (((n 6).mul A) _ p)
  have w := (L _ s).sub (K _ q)
  obtain ⟨i,j⟩ := mixed _ _ _ r
  refine ⟨u,v,e.cub ?_,e.cub ?_⟩
  · rw [i]
    exact (D _ y).add (E _ w)
  · rw [j]
    exact (D _ w).add (J _ y)

abbrev Four (A : Type) := Fin 4 → A
def base {A : Type} (m : Mom A) : Four A := ![m.f,m.e,m.d,m.m]
def east {A : Type} (m : Mom A) : Four A := ![m.e,m.u,m.m,m.y]
def down {A : Type} (m : Mom A) : Four A := ![m.d,m.m,m.v,m.w]
def allowed (x : Four Fam) (ρ t : ℝ) (N : ℕ) (M : ℝ) := ∀ j, box ρ N (x j t) M
def stage (c z : ℝ → ℝ) (t r : ℝ) (h : 1 < r) : Frame :=
  ⟨t,r,h,allowed (base (fam c z)) r⟩

lemma control {t r : ℝ} {h : 1 < r} (e : Admissible (stage c z t r h) c z) :
    ∀ j, Ctrl (stage c z t r h) (east (fam c z) j) ∧
      Ctrl (stage c z t r h) (down (fam c z) j) := by
  have b : ∀ j, Ctrl (stage c z t r h) (base (fam c z) j) := by
    intro j
    exact ⟨1,zero_le_one,Eventually.of_forall (fun _ _ _ _ hg => by rw [one_mul]; exact hg j)⟩
  obtain ⟨u,v,y,w⟩ := more e (relFam c z) (b 0) (b 1) (b 2) (b 3)
  intro j
  fin_cases j
  · exact ⟨b 1,b 2⟩
  · exact ⟨u,b 3⟩
  · exact ⟨b 3,v⟩
  · exact ⟨y,w⟩
end Horn
end
end Sun369

/- Uniform -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries Finset

lemma boundFinite {ι : Type} [Finite ι] (A : ι → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, A i ≤ M := by
  obtain ⟨m,hm⟩ := (Set.finite_range A).bddAbove
  exact ⟨max 1 m,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i => le_trans (hm (mem_range_self i)) (le_max_right _ _)⟩

lemma ctrlFour {F : Frame} {x : Four Fam} (h : ∀ j, Ctrl F (x j)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝 F.point, ∀ N M, 0 ≤ M → F.gate t N M →
      allowed x F.rad t N (A*M) := by
  unfold Ctrl at h
  choose a ha he using h
  obtain ⟨M,hM,hb⟩ := boundFinite a
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  exact fun n m hm e i => (ht i n m hm e).mono (mul_le_mul_of_nonneg_right (hb i) hm)

lemma beginBound {t r : ℝ} (x : Four Fam) (K : ℕ)
    (h : ∀ i n, ContinuousAt (fun y => coeff n (x i y)) t) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 t, allowed x r y K M := by
  obtain ⟨M,hM,hb⟩ := boundFinite (fun p : Fin 4 × Fin (K+1) =>
    r^(p.2.val) * |coeff p.2.val (x p.1 t)|)
  refine ⟨M+1,by positivity,?_⟩
  have e : ∀ p : Fin 4 × Fin (K+1), ∀ᶠ y in 𝓝 t,
      r^p.2.val * |coeff p.2.val (x p.1 y)| < M+1 := by
    intro p
    exact ((h p.1 p.2.val).abs.const_mul _).eventually
      (gt_mem_nhds (lt_of_le_of_lt (hb p) (by linarith)))
  filter_upwards [eventually_all.mpr e] with y hy
  exact fun j n hn => (hy (j,⟨n,Nat.lt_succ_of_le hn⟩)).le

lemma stepBound {x u v : Four Fam} {r t A B M : ℝ} {K : ℕ}
    (hr : 0 ≤ r) (hm : 0 < M) (hk : A+B < K)
    (h : allowed x r t K M)
    (a : ∀ N m, 0 ≤ m → allowed x r t N m → allowed u r t N (A*m))
    (b : ∀ N m, 0 ≤ m → allowed x r t N m → allowed v r t N (B*m))
    (e : ∀ j (n : ℕ), (n:ℝ)*coeff n (x j t) = coeff n (u j t) + coeff n (v j t)) :
    ∀ N, allowed x r t N M := by
  intro N
  induction N with
  | zero => exact fun j n hn => h j n (hn.trans (Nat.zero_le _))
  | succ n ih =>
    intro j m hmn
    by_cases hsmall : m ≤ n
    · exact ih j m hsmall
    by_cases hhead : m ≤ K
    · exact h j m hhead
    let f := fun i => r^m * |coeff m (x i t)|
    obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 4)) f univ_nonempty
    apply le_trans (hi j (mem_univ _))
    by_contra! hi'
    have hm' := hm.trans hi'
    have hh : allowed x r t m (f i) := by
      intro l k hk
      rcases eq_or_lt_of_le hk with rfl|hk
      · exact hi l (mem_univ _)
      · exact (ih l k (by omega)).trans hi'.le
    have hw := ((a m _ hm'.le hh i).add (b m _ hm'.le hh i) hr) m le_rfl
    rw [map_add,← e,abs_mul,Nat.abs_cast,mul_left_comm,← add_mul] at hw
    have hn : A+B < (m:ℝ) := hk.trans (by exact_mod_cast lt_of_not_ge hhead)
    exact (not_lt_of_ge hw) (mul_lt_mul_of_pos_right hn hm')

def wt0 : Four Weight := ![tf,te,td,tm]
def wtE : Four Weight := ![te,tu,tm,ty]
def wtD : Four Weight := ![td,tm,tv,tw]
variable {c z : ℝ → ℝ}

lemma base_eq (c z : ℝ → ℝ) (i : Fin 4) (y : ℝ) :
    base (fam c z) i y = ser (c y) (z y) (wt0 i) := by fin_cases i <;> rfl
lemma east_eq (c z : ℝ → ℝ) (i : Fin 4) (y : ℝ) :
    east (fam c z) i y = ser (c y) (z y) (wtE i) := by fin_cases i <;> rfl
lemma down_eq (c z : ℝ → ℝ) (i : Fin 4) (y : ℝ) :
    down (fam c z) i y = ser (c y) (z y) (wtD i) := by fin_cases i <;> rfl

lemma euler (c z : ℝ → ℝ) (y : ℝ) (j : Fin 4) (n : ℕ) :
    (n:ℝ)*coeff n (base (fam c z) j y) =
    coeff n (east (fam c z) j y)+coeff n (down (fam c z) j y) := by
  rw [base_eq,east_eq,down_eq,atRow,atRow,atRow]
  unfold row
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  fin_cases j <;> simp [wt0,wtE,wtD,tf,te,td,tm,tu,tv,ty,tw] <;> ring

lemma contRow {t : ℝ} (ac : ContinuousAt c t) (az : ContinuousAt z t) (P : Weight) (n : ℕ) :
    ContinuousAt (fun y => row (c y) (z y) n P) t := by
  unfold row term
  fun_prop

theorem uniform {t : ℝ} (ac : ContinuousAt c t) (az : ContinuousAt z t) (h : Region (c t) (z t)) :
    ∃ r M : ℝ, 1 < r ∧ 0 < M ∧ ∀ᶠ y in 𝓝 t, ∀ j n,
      r^n * |row (c y) (z y) n (wt0 j)| ≤ M ∧
      r^n * |row (c y) (z y) n (wtE j)| ≤ M ∧
      r^n * |row (c y) (z y) n (wtD j)| ≤ M := by
  obtain ⟨r,hr,hq,hd⟩ := chooseRad h
  have e : Admissible (stage c z t r hr) c z := ⟨ac,az,h,hq,hd⟩
  obtain ⟨A,hA,a⟩ := ctrlFour (fun j => (control e j).1)
  obtain ⟨B,hB,b⟩ := ctrlFour (fun j => (control e j).2)
  obtain ⟨K,hk⟩ := exists_nat_gt (A+B)
  obtain ⟨M,hM,h0⟩ := beginBound (t := t) (r := r) (base (fam c z)) K (by
    intro i n
    simp only [base_eq,atRow]
    exact contRow ac az _ _)
  refine ⟨r,M+A*M+B*M,hr,by positivity,?_⟩
  filter_upwards [a,b,h0] with y ha hb hy
  have s := stepBound (zero_le_one.trans hr.le) hM hk hy ha hb (euler c z y)
  intro j n
  have u := s n j n le_rfl
  have v := ha n M hM.le (s n) j n le_rfl
  have w := hb n M hM.le (s n) j n le_rfl
  simp only [base_eq,east_eq,down_eq,atRow,stage] at u v w
  exact ⟨u.trans (by nlinarith),v.trans (by nlinarith),w.trans (by nlinarith)⟩
end Horn
end
end Sun369

/- Sum -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open PowerSeries
def sum (P : Weight) (c z : ℝ) := ∑' n, row c z n P
def actual (c z : ℝ) : Mom ℝ :=
  ⟨sum tf c z,sum te c z,sum td c z,sum tm c z,sum tu c z,sum tv c z,sum ty c z,sum tw c z⟩

lemma geometric {r M : ℝ} (h : 1 < r) :
    Summable (fun n : ℕ => M/r^n) := by
  have hp : 0 < r := zero_lt_one.trans h
  simp only [div_eq_mul_inv,← inv_pow]
  exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left M

lemma byGeom {r M : ℝ} {v : ℕ → ℝ} (h : 1 < r) (hv : ∀ n, r^n * |v n| ≤ M) :
    Summable v := by
  have hp : 0 < r := zero_lt_one.trans h
  apply Summable.of_norm_bounded (geometric (M := M) h)
  intro n
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm]
  exact hv n

variable {c z : ℝ}
lemma sums (e : Region c z) (j : Fin 4) :
    Summable (fun n => row c z n (wt0 j)) ∧
    Summable (fun n => row c z n (wtE j)) ∧ Summable (fun n => row c z n (wtD j)) := by
  obtain ⟨r,M,h,_,hh⟩ := uniform (c := fun _ => c) (z := fun _ => z) (t := 0)
    continuousAt_const continuousAt_const e
  have k := hh.self_of_nhds j
  exact ⟨byGeom h (fun n => (k n).1),byGeom h (fun n => (k n).2.1),byGeom h (fun n => (k n).2.2)⟩

def Linked (f : PS) (x : ℝ) := HasSum (fun n => coeff n f) x

namespace Linked
variable {f g : PS} {x y : ℝ}
lemma transfer (e : f = g) (a : Linked f x) (b : Linked g y) : x = y := by
  subst g
  exact HasSum.unique a b
lemma const (x : ℝ) : Linked (C x) x := by
  unfold Linked
  simpa [coeff_C] using (hasSum_ite_eq (0:ℕ) x)
lemma num (n : ℕ) [n.AtLeastTwo] : Linked (OfNat.ofNat n : PS) (OfNat.ofNat n : ℝ) := by
  simpa only [map_ofNat] using const (OfNat.ofNat n)
lemma mul (a : Linked f x) (b : Linked g y) : Linked (f*g) (x*y) := by
  unfold Linked at *
  have hf := a.summable
  have hg := b.summable
  rw [← a.tsum_eq,← b.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.norm hg.norm]
  simp only [coeff_mul]
  exact (summable_sum_mul_antidiagonal_of_summable_norm' hf.norm hf hg.norm hg).hasSum
lemma add (a : Linked f x) (b : Linked g y) : Linked (f+g) (x+y) := by
  unfold Linked at *
  simp only [map_add]
  exact a.add b
lemma sub (a : Linked f x) (b : Linked g y) : Linked (f-g) (x-y) := by
  unfold Linked at *
  simp only [map_sub]
  exact a.sub b
lemma sq (a : Linked f x) : Linked (f^2) (x^2) := by
  rw [pow_two,pow_two]
  exact a.mul a
lemma sh (x : ℝ) : Linked (shift x) x := by
  have e : Linked X 1 := by
    unfold Linked
    simp only [coeff_X]
    exact hasSum_ite_eq 1 1
  simpa only [mul_one] using! (const x).mul e
lemma basic {P : Weight} (e : Summable (fun n => row c z n P)) :
    Linked (ser c z P) (sum P c z) := by
  unfold Linked
  simp only [atRow]
  exact e.hasSum

end Linked

lemma relSum (e : Region c z) : Rel c z (actual c z) := by
  have p := relations c z
  have a : Linked (shift c) c := Linked.sh c
  have b : Linked (C z) z := Linked.const z
  have f : Linked (family c z).f (actual c z).f := Linked.basic (sums e 0).1
  have j : Linked (family c z).e (actual c z).e := Linked.basic (sums e 1).1
  have d : Linked (family c z).d (actual c z).d := Linked.basic (sums e 2).1
  have m : Linked (family c z).m (actual c z).m := Linked.basic (sums e 3).1
  have u : Linked (family c z).u (actual c z).u := Linked.basic (sums e 1).2.1
  have v : Linked (family c z).v (actual c z).v := Linked.basic (sums e 2).2.2
  have y : Linked (family c z).y (actual c z).y := Linked.basic (sums e 3).2.1
  have w : Linked (family c z).w (actual c z).w := Linked.basic (sums e 3).2.2
  have n := Linked.num
  have dt : Linked (det (shift c) (C z)) (det c z) :=
    (n 12).mul ((((n 2).sub a).add (((n 18).mul a).mul b)).sub a.sq)
  have G : Linked (g (shift c)) (g c) := ((n 8).mul a).sub (n 2)
  have H : Linked (h (shift c) (C z)) (h c z) :=
    ((n 4).sub ((n 108).mul b)).add ((n 2).mul a)
  have K : Linked (k (shift c) (C z)) (k c z) := ((n 2).add ((n 36).mul b)).sub ((n 2).mul a)
  have L := (n 2).sub ((n 2).mul a)
  have A := (a.mul ((((n 5).mul d).add ((n 3).mul j)).add f)).add (G.mul m)
  have B := ((a.mul ((((n 2).mul d).add ((n 3).mul j)).add f)).sub
    (((n 36).mul b).mul j)).add (H.mul m)
  have D := a.mul ((d.add ((n 3).mul m)).add ((n 5).mul v))
  have E := (a.mul ((d.add ((n 3).mul m)).add ((n 2).mul v))).sub
    (((n 36).mul b).mul ((j.add ((n 4).mul m)).add u))
  have R := a.mul (((((((n 5).mul d).add ((n 4).mul j)).add f).add
    ((n 13).mul m)).add ((n 5).mul u)).add ((n 6).mul v))
  have S := (a.mul ((((((n 2).mul d).add ((n 4).mul j)).add f).add
    ((n 4).mul m)).add ((n 5).mul u))).add (((n 36).mul b).mul (j.add ((n 3).mul m)))
  exact ⟨Linked.transfer p.u (dt.mul u) (((n 12).mul A).add (((n 6).mul a).mul B)),
    Linked.transfer p.v (dt.mul v) ((L.mul B).sub (K.mul A)),
    Linked.transfer p.y ((dt.mul y).sub ((((n 12).mul G).add (((n 6).mul a).mul H)).mul w))
      (((n 12).mul D).add (((n 6).mul a).mul E)),
    Linked.transfer p.w ((dt.mul w).sub (((L.mul H).sub (K.mul G)).mul y))
      ((L.mul S).sub (K.mul R))⟩
end Horn
end
end Sun369

/- Differentiate -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Horn
open Finset
variable {t : ℝ} {c z a b : ℝ → ℝ}
lemma atZero (P : Weight) : sum P 0 0 = P 0 0 := by
  unfold sum
  rw [tsum_eq_single 0]
  · simp [row,term,coef]
  · intro n hn
    apply sum_eq_zero
    intro k hk
    by_cases h : k = 0
    · subst k; simp [term,zero_pow hn]
    · simp [term,zero_pow h]

lemma init (hc : ContinuousAt c 0) (hz : ContinuousAt z 0)
    (h0 : c 0 = 0) (k0 : z 0 = 0) (h : Region (c 0) (z 0)) (i : Fin 4) :
    Tendsto (fun t : ℝ => sum (wt0 i) (c t⁻¹) (z t⁻¹)) atTop (𝓝 (Cert.unit0 i)) := by
  obtain ⟨r,M,hr,_,e⟩ := uniform hc hz h
  have hp : 0 < r := zero_lt_one.trans hr
  have ht : Tendsto (fun y => sum (wt0 i) (c y) (z y)) (𝓝 0)
      (𝓝 (sum (wt0 i) (c 0) (z 0))) := by
    unfold sum
    apply tendsto_tsum_of_dominated_convergence (f := fun y n => row (c y) (z y) n (wt0 i))
      (geometric (M := M) hr) (fun n => (contRow hc hz _ n).tendsto)
    filter_upwards [e] with y hy
    intro n
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm]
    exact (hy i n).1
  have eq : sum (wt0 i) (c 0) (z 0) = Cert.unit0 i := by
    rw [h0,k0,atZero]
    fin_cases i <;> norm_num [wt0,tf,te,td,tm,Cert.unit0]
  rw [eq] at ht
  exact ht.comp tendsto_inv_atTop_zero

lemma powerD {u : ℝ → ℝ} {A : ℝ} (h : HasDerivAt u (A*u t) t) (n : ℕ) :
    HasDerivAt (fun t => u t ^ n) ((n:ℝ)*A*u t^n) t := by
  cases n with
  | zero => simp; exact hasDerivAt_const _ _
  | succ n =>
    convert! h.pow (n+1) using 1
    simp only [Nat.add_sub_cancel,pow_succ]
    ring

lemma termD (hc : HasDerivAt c (a t*c t) t) (hz : HasDerivAt z ((b t-a t)*z t) t)
    (j k : ℕ) : HasDerivAt (fun y => term (c y) (z y) j k)
      ((a t*j+b t*k)*term (c t) (z t) j k) t := by
  have h : HasDerivAt (fun y => -c y*z y) (b t*(-c t*z t)) t := by
    convert! hc.neg.mul hz using 1
    simp only [Pi.neg_apply]
    ring
  convert! ((powerD hc j).const_mul (coef j k)).mul (powerD h k) using 1
  unfold term
  ring

lemma weightE (i : Fin 4) (j k : ℝ) : wtE i j k = j*wt0 i j k := by
  fin_cases i <;> simp [wtE,wt0,tf,te,td,tm,tu,ty] <;> ring
lemma weightD (i : Fin 4) (j k : ℝ) : wtD i j k = k*wt0 i j k := by
  fin_cases i <;> simp [wtD,wt0,tf,te,td,tm,tv,tw] <;> ring

lemma rowD (hc : HasDerivAt c (a t*c t) t) (hz : HasDerivAt z ((b t-a t)*z t) t)
    (i : Fin 4) (n : ℕ) : HasDerivAt (fun y => row (c y) (z y) n (wt0 i))
      (a t * row (c t) (z t) n (wtE i) + b t * row (c t) (z t) n (wtD i)) t := by
  unfold row
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  convert! (termD hc hz (n-k) k).mul_const (wt0 i (n-k : ℕ) k) using 1
  rw [weightE,weightD]
  ring

lemma major {A B M r u v : ℝ} {n : ℕ} (hr : 0 < r) (hM : 0 < M)
    (hu : r^n * |u| ≤ M) (hv : r^n * |v| ≤ M)
    {L : ℝ} (h : |A| + |B| ≤ L) : ‖A*u+B*v‖ ≤ L*M/r^n := by
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (|A*u| + |B*v|)*r^n := by gcongr; exact abs_add_le _ _
    _ = |A| * (r^n*|u|) + |B| * (r^n*|v|) := by rw [abs_mul,abs_mul]; ring
    _ ≤ |A| * M + |B| * M := by gcongr
    _ ≤ _ := by rw [← add_mul]; gcongr

theorem derivSum (hc : ∀ y > 0, HasDerivAt c (a y*c y) y)
    (hz : ∀ y > 0, HasDerivAt z ((b y-a y)*z y) y)
    (ha : ContinuousAt a t) (hb : ContinuousAt b t)
    (ht : 0 < t) (h : Region (c t) (z t)) (i : Fin 4) :
    HasDerivAt (fun y => sum (wt0 i) (c y) (z y))
      (a t*sum (wtE i) (c t) (z t) + b t*sum (wtD i) (c t) (z t)) t := by
  obtain ⟨r,M,hr,hM,e⟩ := uniform (hc t ht).continuousAt (hz t ht).continuousAt h
  have hp : 0 < r := zero_lt_one.trans hr
  let L := |a t| + |b t| + 1
  have he : ∀ᶠ y in 𝓝 t, 0 < y ∧ |a y|+|b y| < L :=
    (eventually_gt_nhds ht).and ((ha.abs.add hb.abs).eventually
      (gt_mem_nhds (show |a t|+|b t| < L by dsimp [L]; linarith)))
  obtain ⟨l,u,hlu,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and e)
  let f := fun n y => row (c y) (z y) n (wt0 i)
  let g := fun n y => a y * row (c y) (z y) n (wtE i) + b y * row (c y) (z y) n (wtD i)
  have d : ∀ n y, y ∈ Ioo l u → HasDerivAt (f n) (g n y) y :=
    fun n y hy => rowD (hc y (sub hy).1.1) (hz y (sub hy).1.1) i n
  have k : ∀ n y, y ∈ Ioo l u → ‖g n y‖ ≤ L*M/r^n := by
    intro n y hy
    have z' := (sub hy).2 i n
    exact major hp hM z'.2.1 z'.2.2 (sub hy).1.2.le
  obtain ⟨sf,se,sd⟩ := sums h i
  have w := hasDerivAt_tsum_of_isPreconnected (geometric hr) isOpen_Ioo
    (convex_Ioo l u).isPreconnected d k hlu sf hlu
  have q := (se.hasSum.mul_left (a t)).add (sd.hasSum.mul_left (b t))
  convert! w using 1
  exact q.tsum_eq.symm
end Horn
end
end Sun369

/- Link -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Horn
structure Col where
  u : Q
  v : Q
  y : Q
  w : Q
def coord (i j : Fin 4) : ℝ := if i=j then 1 else 0
def pick (i j : Fin 4) : F := if i=j then 1 else 0
def column (p : Data) (t : ℝ) (j : Fin 4) (l : Col) : Mom ℝ :=
  ⟨coord 0 j,coord 1 j,coord 2 j,coord 3 j,p.ev l.u t,p.ev l.v t,p.ev l.y t,p.ev l.w t⟩

def checkRel (p : Data) (r : Path) (j : Fin 4) (l : Col) : Bool :=
  let M := F.mul p.D.j.p
  let c := r.c.f
  let z := r.z.f
  let f := pick 0 j
  let e := pick 1 j
  let d := pick 2 j
  let m := pick 3 j
  let u := l.u.f
  let v := l.v.f
  let y := l.y.f
  let w := l.w.f
  let dt := M 12 (2-c+M (M 18 c) z-M c c)
  let G := M 8 c - 2
  let H := 4-M 108 z+M 2 c
  let K := 2+M 36 z-M 2 c
  let L := 2-M 2 c
  let A := M 12 G+M (M 6 c) H
  let B := M L H-M K G
  let v0 := M c (M 5 d + M 3 e + f) + M G m
  let v1 := M c (M 2 d + M 3 e + f) - M (M 36 z) e + M H m
  let v2 := M c (d+M 3 m+M 5 v)
  let v3 := M c (d+M 3 m+M 2 v)-M (M 36 z) (e+M 4 m+u)
  let v4 := M c (M 5 d+M 4 e+f+M 13 m+M 5 u+M 6 v)
  let v5 := M c (M 2 d+M 4 e+f+M 4 m+M 5 u)+M (M 36 z) (e+M 3 m)
  (M dt u - (M 12 v0+M (M 6 c) v1)).ok &&
  (M dt v - (M L v1-M K v0)).ok &&
  (M dt y-M A w - (M 12 v2+M (M 6 c) v3)).ok &&
  (M dt w-M B y - (M L v5-M K v4)).ok

def checkA (p : Data) (r : Path) (j : Fin 4) (l : Col) : Bool :=
  let M := F.mul p.D.j.p
  let a := (r.A 0 1).f
  let b := (r.A 0 2).f
  let u := ![pick 1 j,l.u.f,pick 3 j,l.y.f]
  let v := ![pick 2 j,pick 3 j,l.v.f,l.w.f]
  check4 (fun k => (M a (u k)+M b (v k)-(r.A k j).f).ok)
def Matches (p : Data) (r : Path) (cols : Vec Col) : Prop :=
  let M := F.mul p.D.j.p
  let x := F.ofP P.v
  let a := (r.A 0 1).f
  let b := (r.A 0 2).f
  (r.c.start 0 && r.z.start 0 &&
   (M x (r.c.diff p.D)+M a r.c.f).ok &&
   (M x (r.z.diff p.D)+M (b-a) r.z.f).ok &&
   check4 (fun j => checkRel p r j (cols j) && checkA p r j (cols j))) = true

lemma evalPick (i j : Fin 4) (x s : ℝ) : (pick i j).val x s = coord i j := by
  unfold pick coord
  split
  · exact F.one _ _
  · simpa using F.num 0 x s
lemma F.n5 (x s : ℝ) : (5 : F).val x s = 5 := by simpa using F.num 5 x s
lemma F.n6 (x s : ℝ) : (6 : F).val x s = 6 := by simpa using F.num 6 x s
lemma F.n13 (x s : ℝ) : (13 : F).val x s = 13 := by simpa using F.num 13 x s
lemma F.n36 (x s : ℝ) : (36 : F).val x s = 36 := by simpa using F.num 36 x s
lemma F.n108 (x s : ℝ) : (108 : F).val x s = 108 := by simpa using F.num 108 x s

variable {p : Data} {r : Path} {j : Fin 4} {l : Col} {t : ℝ}

lemma checkedRel (h : checkRel p r j l = true) (ht : 0 ≤ t) :
    Rel (p.ev r.c t) (p.ev r.z t) (column p t j l) := by
  simp only [checkRel,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have ha := F.zero a t (p.rad t)
  have hb := F.zero b t (p.rad t)
  have hc := F.zero c t (p.rad t)
  have hd := F.zero d t (p.rad t)
  simp only [p.mul ht,F.add _ _ ht,F.sub _ _ ht,evalPick,F.two,F.n3,F.four,F.n5,
    F.n6,F.n8,F.n12,F.n13,Bounds.n18,F.n36,F.n108] at ha hb hc hd
  constructor <;> unfold det <;> rw [sq]
  · exact sub_eq_zero.mp ha
  · exact sub_eq_zero.mp hb
  · exact sub_eq_zero.mp hc
  · exact sub_eq_zero.mp hd

lemma checkedA (h : checkA p r j l = true) (ht : 0 ≤ t) (i : Fin 4) :
    p.ev (r.A 0 1) t * east (column p t j l) i +
    p.ev (r.A 0 2) t * down (column p t j l) i = p.ev (r.A i j) t := by
  unfold checkA at h
  have e := F.zero (all4 h i) t (p.rad t)
  fin_cases i <;> simp [p.mul ht,F.sub _ _ ht,F.add _ _ ht,evalPick] at e <;> exact sub_eq_zero.mp e

variable {cols : Vec Col}

lemma matching (h : Matches p r cols) (ht : 0 ≤ t) :
    r.c.start 0 = true ∧ r.z.start 0 = true ∧
    t*p.dv r.c t + p.ev (r.A 0 1) t*p.ev r.c t = 0 ∧
    t*p.dv r.z t + (p.ev (r.A 0 2) t-p.ev (r.A 0 1) t)*p.ev r.z t = 0 ∧
    ∀ j, Rel (p.ev r.c t) (p.ev r.z t) (column p t j (cols j)) ∧
      ∀ i, p.ev (r.A 0 1) t * east (column p t j (cols j)) i +
      p.ev (r.A 0 2) t * down (column p t j (cols j)) i = p.ev (r.A i j) t := by
  simp only [Matches,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨u,v⟩,a⟩,b⟩,e⟩ := h
  have ha := F.zero a t (p.rad t)
  have hb := F.zero b t (p.rad t)
  simp only [p.mul ht,F.sub _ _ ht,F.add _ _ ht,F.var] at ha hb
  refine ⟨u,v,ha,hb,fun j => ?_⟩
  obtain ⟨hc,hd⟩ := Bool.and_eq_true _ _ |>.mp (all4 e j)
  exact ⟨checkedRel hc ht,checkedA hd ht⟩
end Cert
end
end Sun369

/- Tables -/
namespace Sun369.Cert
noncomputable section
def cols0 : Vec Col := ![
  ⟨rat [0,2,120,2970,38880,284470,1104936,1783470] [1,65,1805,27541,247875,1309107,3734703,4401783] (by decide +kernel),
    rat [0,0,-6,-192,-2292,-12096,-23814] [1,56,1301,15832,105387,360624,489087] (by decide +kernel),
    rat [0,0,4,412,17188,299836,-2693868,-282571380,-7907921932,-136560596884,-1656884747764,-14740490192428,-97305466071060,-473259381254604,-1652745329828388,-3929906534596092,-5706765675769860,-3823656837831900] [1,147,10224,446744,13733764,315191828,5591383552,78301451880,876176462638,7876597520978,56865128061680,327657252165288,1487391041626260,5203479339947988,13533979935766176,24629895866026584,27959066681738553,14879171025588915] (by decide +kernel),
    rat [0,0,-4,-580,-37768,-1473064,-38596284,-720395772,-9891205520,-101537729072,-782840897084,-4505414727164,-19008303170376,-56781085650216,-112779716581764,-131826579257412,-66994379108640] [1,138,8982,365906,10440610,221226338,3600346510,45898333290,463091463028,3708774353726,23486158878146,116281822261974,440854641268494,1235787568531542,2411891818982298,2922869495185902,1653241225065435] (by decide +kernel)⟩,
  ⟨rat [0,6,324,7434,92520,657066,2518740,4064454] [1,65,1805,27541,247875,1309107,3734703,4401783] (by decide +kernel),
    rat [0,-3,-183,-4731,-67335,-570753,-2884941,-8059905,-9608949] [1,74,2394,44010,500948,3603310,15938214,39456606,41572395] (by decide +kernel),
    rat [0,-2,-276,-18412,-787476,-24099732,-557200932,-10018323964,-142197850212,-1603440585368,-14362294232508,-101582013149316,-560276682652476,-2359146400956108,-7324171917748236,-15800849703760788,-21154308505795404,-13236700214325510] [1,147,10224,446744,13733764,315191828,5591383552,78301451880,876176462638,7876597520978,56865128061680,327657252165288,1487391041626260,5203479339947988,13533979935766176,24629895866026584,27959066681738553,14879171025588915] (by decide +kernel),
    rat [0,2,228,11914,377628,8097786,124105188,1401717442,11900365116,77478407462,401013864396,1764420412926,7076785218804,25341793622622,70622924633964,126038220984630,103933290581172] [1,138,8982,365906,10440610,221226338,3600346510,45898333290,463091463028,3708774353726,23486158878146,116281822261974,440854641268494,1235787568531542,2411891818982298,2922869495185902,1653241225065435] (by decide +kernel)⟩,
  ⟨rat [0,10,588,14262,182856,1308566,4960620,7790250] [1,65,1805,27541,247875,1309107,3734703,4401783] (by decide +kernel),
    rat [0,-1,-75,-1746,-18054,-86477,-155535] [1,56,1301,15832,105387,360624,489087] (by decide +kernel),
    rat [0,2,322,23664,1052560,31583416,671936152,10296946576,111303035568,760612659084,1436065368812,-35883140363248,-512376338565520,-3875612733944136,-19492746456134824,-67350211658236176,-154976741625145776,-215198013370184190,-136959405246885150] [1,156,11547,538760,17754460,438795704,8428110004,128623903848,1580889529558,15762185684720,127754505750482,839443404720408,4436306311113852,18589998714584328,60365293995298068,146435715287922168,249628129475977809,266510771161235892,133912539230300235] (by decide +kernel),
    rat [0,0,-30,-4438,-300214,-12350446,-346149606,-7009006206,-105987308990,-1219022581718,-10749812253626,-72635109574754,-372560898358338,-1422045317662698,-3899547343587778,-7223701479631434,-8033194639487178,-4002121169952210] [1,147,10224,446744,13733764,315191828,5591383552,78301451880,876176462638,7876597520978,56865128061680,327657252165288,1487391041626260,5203479339947988,13533979935766176,24629895866026584,27959066681738553,14879171025588915] (by decide +kernel)⟩,
  ⟨rat [-1,-47,-833,-5527,19173,517083,2925405,5696235] [1,65,1805,27541,247875,1309107,3734703,4401783] (by decide +kernel),
    rat [1,56,1248,13200,46658,-366728,-4609128,-18720576,-27605691] [2,148,4788,88020,1001896,7206620,31876428,78913212,83144790] (by decide +kernel),
    rat [0,4,640,45728,1951504,55760096,1127026080,16500730688,174587593072,1279606330536,5479158608192,-688490382688,-200736267330320,-1578342109814016,-6869713697477472,-18419794389385344,-28647375758005104,-19932050410562700] [1,147,10224,446744,13733764,315191828,5591383552,78301451880,876176462638,7876597520978,56865128061680,327657252165288,1487391041626260,5203479339947988,13533979935766176,24629895866026584,27959066681738553,14879171025588915] (by decide +kernel),
    rat [0,7,781,39023,1135573,20659331,222433857,751973051,-18221553863,-375132808875,-3857595122137,-26016871850131,-121198107495905,-387562186659615,-811474978104117,-996387565414743,-537673354894701] [1,138,8982,365906,10440610,221226338,3600346510,45898333290,463091463028,3708774353726,23486158878146,116281822261974,440854641268494,1235787568531542,2411891818982298,2922869495185902,1653241225065435] (by decide +kernel)⟩]
theorem match0 : Matches curve0 path0 cols0 := by unfold Matches; decide +kernel
def cols1 : Vec Col := ![
  ⟨rat [0,2,112,2836,42956,433822,3081892,15829720,59472248,163325822,323681464,449897876,415392572,228461922,56571060] [1,58,1529,24260,258577,1956486,10823633,44403128,135441403,304745542,495786515,562274820,416851443,178668666,32725539] (by decide +kernel),
    rat [0,0,0,0,-6,-168,-1968,-12552,-47556,-109560,-150288,-112728,-35574] [1,50,1118,14766,128151,768852,3263156,9840508,20822623,29918970,27385902,14078934,2975049] (by decide +kernel),
    rat [0,0,0,0,4,348,11792,106008,-6515684,-332992620,-8792567032,-163149555984,-2329911646268,-26741888425924,-252996352321024,-2005381840744856,-13467004687085956,-77212567049294572,-379963368150425384,-1610303930406312160,-5888204793585444436,-18584868105764749772,-50588909089225318448,-118495936430268849304,-237959720615523182476,-407498876296202549668,-590688122278730970440,-717547455559681023248,-720648274415122626420,-587362680657377887180,-378430541955268030176,-185353139406985785576,-64809205381133567244,-14401885278321229572,-1527731396695242648] [1,133,8516,349646,10344214,234942054,4261963006,63432514150,789630020786,8339703938018,75546748045942,591928242612054,4037867207733742,24103192613201758,126396733059399974,583993120668217646,2382273116866930852,8591217747786801564,27406335739358426886,77326062901082293962,192800593667115492354,424117969272649755954,821045320182670250394,1393833377164630844754,2065103705070762174846,2653475476487537198574,2932415990136314555490,2756935257365949227154,2173188421759739410170,1408148275174963327242,729499655673830917314,290036348677743520410,82904140556533833003,15120642663036659727,1316377256165897310] (by decide +kernel),
    rat [0,0,0,0,-4,-520,-31552,-1196420,-31963792,-642323952,-10113256608,-128235697224,-1335175143916,-11576963127768,-84462615870624,-522422039795356,-2754157573457064,-12419558083135392,-47999071484125504,-159075800219273328,-451699599802204764,-1096420041906607672,-2266293639588035456,-3966609119569184636,-5833051035710711040,-7131021150685576048,-7144595172365266976,-5752635568087920328,-3620989531812909876,-1710489743109272808,-568034923263864480,-117657370196505828,-11359398149563464] [1,125,7505,288231,7955811,168125025,2829448885,38947547795,446925700691,4335875306745,35943562884381,256685111162811,1589007126703063,8567599376786333,40376859651375617,166734650312563047,604250458201294689,1923132928738250535,5374517269238181027,13175462531056089861,28277203457046782169,52970253774658510131,86234051957887565487,121288169980286709417,146223773691705279153,149515417170741161763,127831142161627190703,89616531194778922137,50113608423608935341,21457564643523701007,6589445865943020507,1287570671438645277,119670659651445210] (by decide +kernel)⟩,
  ⟨rat [0,6,336,8508,128832,1300170,9225408,47308296,177399024,486208986,961745088,1334572476,1230634320,676238166,167365296] [1,58,1529,24260,258577,1956486,10823633,44403128,135441403,304745542,495786515,562274820,416851443,178668666,32725539] (by decide +kernel),
    rat [0,0,0,-3,-162,-3963,-58164,-571695,-3977646,-20188119,-75890136,-212273817,-439684734,-664142817,-709934580,-508198197,-218329650,-42528717] [1,68,2140,41378,550320,5340394,39137052,221115842,974330618,3364466146,9093222708,19095961142,30713362424,36937554830,31958946900,18646930278,6499083357,1005566562] (by decide +kernel),
    rat [0,0,0,-2,-238,-13958,-540450,-15572874,-355521206,-6660936110,-104495108426,-1388708928506,-15747431438550,-153122622623630,-1281549990977626,-9260090152339138,-57907689765414302,-313978691016909494,-1477864028665580610,-6041824587247389734,-21448820822711129194,-66051461846510497202,-176093540356891164166,-405192950738093193726,-801249362896033240194,-1353712738345248211178,-1938947479604870537150,-2330317040942026670942,-2317910005481696104530,-1872681692179040695482,-1196856658123181101566,-581859427622738162742,-202040978111834272938,-44606132986404577842,-4702762407152505654] [1,133,8516,349646,10344214,234942054,4261963006,63432514150,789630020786,8339703938018,75546748045942,591928242612054,4037867207733742,24103192613201758,126396733059399974,583993120668217646,2382273116866930852,8591217747786801564,27406335739358426886,77326062901082293962,192800593667115492354,424117969272649755954,821045320182670250394,1393833377164630844754,2065103705070762174846,2653475476487537198574,2932415990136314555490,2756935257365949227154,2173188421759739410170,1408148275174963327242,729499655673830917314,290036348677743520410,82904140556533833003,15120642663036659727,1316377256165897310] (by decide +kernel),
    rat [0,0,0,2,192,8314,206806,2918372,9586454,-597367356,-17033149028,-277929501474,-3319288249988,-31261360222746,-240365046616438,-1538391399281688,-8293723540919510,-37943905855717704,-147966253224345464,-492882040251763170,-1402769368140250360,-3405891485826991706,-7031421748079850614,-12278544956280723196,-18000201967776367350,-21924752299755075260,-21876576757596450276,-17537098400776000446,-10987990409632241412,-5166003180136027590,-1707348824531286570,-351944084032633872,-33817130913226122] [1,125,7505,288231,7955811,168125025,2829448885,38947547795,446925700691,4335875306745,35943562884381,256685111162811,1589007126703063,8567599376786333,40376859651375617,166734650312563047,604250458201294689,1923132928738250535,5374517269238181027,13175462531056089861,28277203457046782169,52970253774658510131,86234051957887565487,121288169980286709417,146223773691705279153,149515417170741161763,127831142161627190703,89616531194778922137,50113608423608935341,21457564643523701007,6589445865943020507,1287570671438645277,119670659651445210] (by decide +kernel)⟩,
  ⟨rat [0,10,548,13604,202360,2010182,14066444,71257976,264323824,717315478,1405617116,1932392548,1764750232,959765274,234872820] [1,58,1529,24260,258577,1956486,10823633,44403128,135441403,304745542,495786515,562274820,416851443,178668666,32725539] (by decide +kernel),
    rat [0,-1,-42,-783,-8572,-61338,-301332,-1034894,-2471712,-3988965,-4094498,-2366883,-568260] [1,50,1118,14766,128151,768852,3263156,9840508,20822623,29918970,27385902,14078934,2975049] (by decide +kernel),
    rat [0,2,270,17556,732288,22017808,508359616,9375210480,141821185792,1793126199992,19209156351384,176093080886432,1391143315092768,9514682857491376,56467747387061344,290729525944076400,1294108664357233024,4939160622264967948,15888969864575434020,41499675214740521000,79474282707484134304,65070272520795368688,-265425611524934632064,-1603981415333684154288,-5250952023840924666112,-12867044639958971661128,-25392425434229099004744,-41359458829712216182400,-55992572180381788774304,-62865862134109754083504,-58013788033767535321248,-43314096827361444393648,-25531412848876626839424,-11439845901073810227582,-3661918913646557074818,-745971177267332068572,-72671704429437169056] [1,141,9591,419237,13235058,321541872,6255285792,100112580792,1343971727052,15354501759956,150950309778732,1288038970297788,9604307377135536,62917340943804288,363638813250085200,1860302103888636776,8444582145866071734,34073327010072642486,122341082007189078770,391080144041604526254,1112878790008716539796,2817109410521478928368,6334795604702138713920,12627493600625140163400,22247269244397181687212,34506472265864573889636,46876360557814996067388,55404493419819374855388,56485246372186793337792,49119943480278320107296,35899758496430671047120,21615664620992987458584,10427691142390622086737,3868753602570486048261,1034227064682331338159,176858087342730435477,14480149817824870410] (by decide +kernel),
    rat [0,0,-2,-246,-14572,-554148,-15216218,-321710526,-5453232100,-76181319588,-894595798322,-8959809227486,-77365341431980,-580520590175252,-3807019351869506,-21904362789256294,-110836475904497156,-493766580877091348,-1936683324296121838,-6681741012893590082,-20240752990714111524,-53691291186574198444,-124267928184822910990,-249797332153862784986,-433575196760216120588,-645091061474458465964,-815203824622680680998,-864793716880847855722,-758497255880702947908,-538989934810496060316,-301710782692982019798,-127684911267100099458,-38271283909665688332,-7211143829196063900,-638959743053239608] [1,133,8516,349646,10344214,234942054,4261963006,63432514150,789630020786,8339703938018,75546748045942,591928242612054,4037867207733742,24103192613201758,126396733059399974,583993120668217646,2382273116866930852,8591217747786801564,27406335739358426886,77326062901082293962,192800593667115492354,424117969272649755954,821045320182670250394,1393833377164630844754,2065103705070762174846,2653475476487537198574,2932415990136314555490,2756935257365949227154,2173188421759739410170,1408148275174963327242,729499655673830917314,290036348677743520410,82904140556533833003,15120642663036659727,1316377256165897310] (by decide +kernel)⟩,
  ⟨rat [-1,-37,-446,874,88073,1204317,9230860,46338172,159646625,380769125,618070066,651063066,400767831,109256931] [1,55,1364,20168,198073,1362267,6736832,24192632,62863507,116155021,147321452,120310464,55920051,10908513] (by decide +kernel),
    rat [1,59,1603,26591,300975,2459995,14982315,69139559,243331769,651775273,1314424497,1952995685,2057972621,1436158913,576030945,84836565,-9467766] [2,130,3890,71086,887382,8018642,54218178,279577150,1109929786,3399142934,7989016614,14224872442,18752107522,17618787094,11061532518,4109263002,670377708] (by decide +kernel),
    rat [0,10,1238,73550,2792290,76103090,1585933886,26280297478,355548683690,4001244562034,37967697324814,306830607731270,2127307260442154,12719638505740474,65816316267476246,295277915560028510,1149086077168590610,3874693750872604766,11290600462754190338,28299582256152471210,60577360579961598822,109542554245067870166,164518824886927906746,199381193387678045010,184068418315958711742,110203991597330271654,8415670320743047578,-68509069801630258878,-88240390964331188850,-62872174113329804994,-28231598983323459726,-7532906193074797110,-919790110412530938] [1,127,7745,302033,8462311,181449891,3097102861,43216847965,502455007247,4936022262851,41408519403613,299052925824717,1870872978152923,10186478411861767,48440005784853065,201674780252343353,736264383289193149,2358558425780552493,6628605735072373587,16327402658623080003,35178726099725650053,66098988746688135609,107842852805010586263,151885361614374106695,183205860139422258309,187272061121636688465,159930882151694099919,111901414361054431455,62401996228165922169,26623568556477911133,8140278281470150995,1582561980621414243,146264139573988590] (by decide +kernel),
    rat [0,1,111,5901,199927,4844472,89285532,1299035638,15277623234,147438248895,1177594747273,7805182437855,42755433878733,190734624785770,667402363223922,1640073035861604,1450244636234092,-10512421516561953,-71771366920133631,-273727382376544965,-769103234364294687,-1700311996212928620,-3020765236389189192,-4329352594481981754,-4974789621103840206,-4516857293311469439,-3162538695449182617,-1642933532877619527,-594220927844468997,-132935174967402198,-13763841718610214] [1,119,6782,246468,6415965,127411023,2007239062,25757414216,274316063837,2458162195779,18725745135174,122207180589756,687232336947961,3344340729790763,14125724240099390,51881238303849840,165831510217301139,461212722699795141,1114757341083699930,2336003980255734012,4228363505759078727,6576036917802431661,8722558899241266978,9768484324617222600,9109837650830540751,6940032344202913857,4202409238934840802,1941784663343652612,641217293133452451,134198914630112793,13296739961271690] (by decide +kernel)⟩]
theorem match1 : Matches curve1 path1 cols1 := by unfold Matches; decide +kernel
end
end Sun369.Cert

/- Matrix -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Horn Finset
variable {c z : ℝ}
lemma relUnique (h : Region c z) {x x' : Mom ℝ} (u : Rel c z x) (v : Rel c z x')
    (e : base x = base x') : x = x' := by
  have hd : det c z ≠ 0 := by
    unfold det
    have := h.c0
    have := h.z0
    have := h.c1
    nlinarith [mul_nonneg h.c0 h.z0]
  have he : discr c z ≠ 0 := by
    have k : cubic c z = (1-c)^3 + 27*c*z := by unfold cubic ca cb cc; ring
    have hp : 0 < 1-c := sub_pos.mpr h.c1
    have hz : 0 < 1-4*z := by linarith [h.z1]
    have := h.c0
    have := h.z0
    rw [discr,k]
    positivity
  have f : x.f = x'.f := congrFun e 0
  have g : x.e = x'.e := congrFun e 1
  have d : x.d = x'.d := congrFun e 2
  have m : x.m = x'.m := congrFun e 3
  have a : x.u = x'.u := by
    apply mul_left_cancel₀ hd
    rw [u.u,v.u]
    simp only [topU,r0,r1,f,g,d,m]
  have b : x.v = x'.v := by
    apply mul_left_cancel₀ hd
    rw [u.v,v.v]
    simp only [topV,r0,r1,f,g,d,m]
  have y : x.y = x'.y := by
    apply mul_left_cancel₀ he
    rw [(mixed _ _ _ u).1,(mixed _ _ _ v).1]
    simp only [topY,topW,r2,r3,r4,r5,f,g,d,m,a,b]
  have w : x.w = x'.w := by
    apply mul_left_cancel₀ he
    rw [(mixed _ _ _ u).2,(mixed _ _ _ v).2]
    simp only [topY,topW,r2,r3,r4,r5,f,g,d,m,a,b]
  cases x
  cases x'
  simp_all only

def lin (y : Vec (Mom ℝ)) (t : Vec ℝ) : Mom ℝ :=
  ⟨∑ j, (y j).f * t j,∑ j, (y j).e * t j,∑ j, (y j).d * t j,∑ j, (y j).m * t j,
    ∑ j, (y j).u * t j,∑ j, (y j).v * t j,∑ j, (y j).y * t j,∑ j, (y j).w * t j⟩

lemma relLin {y : Vec (Mom ℝ)} (t : Vec ℝ) (h : ∀ j, Rel c z (y j)) :
    Rel c z (lin y t) := by
  constructor <;>
    simp only [lin,topU,topV,topY,topW,r0,r1,r2,r3,r4,r5,
      Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro j _
  · have e := (h j).u
    unfold topU r0 r1 at e
    linear_combination t j*e
  · have e := (h j).v
    unfold topV r0 r1 at e
    linear_combination t j*e
  · have e := (h j).y
    unfold topY r2 r3 at e
    linear_combination t j*e
  · have e := (h j).w
    unfold topW r4 r5 at e
    linear_combination t j*e

lemma linEast (y : Vec (Mom ℝ)) (t : Vec ℝ) (i : Fin 4) :
    east (lin y t) i = ∑ j, east (y j) i*t j := by fin_cases i <;> rfl
lemma linDown (y : Vec (Mom ℝ)) (t : Vec ℝ) (i : Fin 4) :
    down (lin y t) i = ∑ j, down (y j) i*t j := by fin_cases i <;> rfl

lemma actualMatrix {p : Data} {r : Path} {cols : Vec Col} {t : ℝ}
    (m : Matches p r cols) (ht : 0 ≤ t) (e : Region (p.ev r.c t) (p.ev r.z t)) (i : Fin 4) :
    let u := actual (p.ev r.c t) (p.ev r.z t)
    p.ev (r.A 0 1) t * east u i + p.ev (r.A 0 2) t * down u i =
      ∑ j, p.ev (r.A i j) t * base u j := by
  intro u
  have g := (matching m ht).2.2.2.2
  let y := fun j => column p t j (cols j)
  have r' := relLin (y := y) (base u) (fun j => (g j).1)
  have id : base (lin y (base u)) = base u := by
    funext j
    fin_cases j <;> simp [base,lin,y,column,coord]
  have a : u = lin y (base u) := relUnique e (relSum e) r' id.symm
  calc
    _ = p.ev (r.A 0 1) t * east (lin y (base u)) i +
        p.ev (r.A 0 2) t * down (lin y (base u)) i := by rw [← a]
    _ = _ := by
      rw [linEast,linDown,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc,← mul_assoc,← add_mul]
      exact congrArg (· * base u j) ((g j).2 i)

end Cert
end
end Sun369

/- Assemble -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Horn
variable {p : Data} {r : Path} {o : Bounds} {cols : Vec Col}
    {i : Bool} {n : ℕ} {b t : ℝ}

def sol (p : Data) (r : Path) (j : Fin 4) (t : ℝ) :=
  Horn.sum (wt0 j) (p.fn r.c t) (p.fn r.z t)
def rate (p : Data) (r : Path) (j : Fin 4) (t : ℝ) := p.fn (r.A 0 j) t/t

lemma solBase (p : Data) (r : Path) (j : Fin 4) (t : ℝ) :
    base (actual (p.fn r.c t) (p.fn r.z t)) j = sol p r j t := by fin_cases j <;> rfl
lemma sumEast (c z : ℝ) (j : Fin 4) :
    east (actual c z) j = Horn.sum (wtE j) c z := by fin_cases j <;> rfl
lemma sumDown (c z : ℝ) (j : Fin 4) :
    down (actual c z) j = Horn.sum (wtD j) c z := by fin_cases j <;> rfl

lemma rateC (m : Matches p r cols) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (p.fn r.c) (rate p r 1 t * p.fn r.c t) t := by
  have e := (matching m (inv_pos.mpr ht).le).2.2.1
  convert! p.dfn r.c ht using 1
  unfold rate Data.fn
  field_simp at e ⊢
  linarith

lemma rateZ (m : Matches p r cols) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (p.fn r.z) ((rate p r 2 t-rate p r 1 t)*p.fn r.z t) t := by
  have e := (matching m (inv_pos.mpr ht).le).2.2.2.1
  convert! p.dfn r.z ht using 1
  unfold rate Data.fn
  field_simp at e ⊢
  linarith

lemma rateCont (p : Data) (r : Path) (j : Fin 4) (ht : 0 < t) :
    ContinuousAt (rate p r j) t :=
  (p.dfn (r.A 0 j) ht).continuousAt.div continuousAt_id ht.ne'

theorem fromRows (h : p.Valid i) (g : o.Valid p r n) (m : Matches p r cols) (hb : 0 < b) :
    System p r (sol p r) b := by
  have reg := fun {x} hx => (Bounds.unpack g (x := x) hx).2.2.2.2
  refine ⟨hb,?_,?_⟩
  · intro j
    have hd := h.init
    simp only [Data.sanity,Bool.and_eq_true] at hd
    have dd := hd.1.1.1.1.1.1.1.1
    obtain ⟨cc,zz,_⟩ := matching m (le_refl 0)
    exact Horn.init (p.dev r.c le_rfl).continuousAt (p.dev r.z le_rfl).continuousAt
      (by simpa [Data.ev] using Q.initial dd cc) (by simpa [Data.ev] using Q.initial dd zz)
      (reg le_rfl) j
  · intro t ht j
    have hp := hb.trans_le ht
    have hx := (inv_pos.mpr hp).le
    have a := actualMatrix m hx (reg hx) j
    change p.fn (r.A 0 1) t * east (actual (p.fn r.c t) (p.fn r.z t)) j +
      p.fn (r.A 0 2) t * down (actual (p.fn r.c t) (p.fn r.z t)) j =
      ∑ k, p.fn (r.A j k) t * base (actual (p.fn r.c t) (p.fn r.z t)) k at a
    simp only [sumEast,sumDown,solBase] at a
    convert! derivSum (rateC m) (rateZ m) (rateCont p r 1 hp) (rateCont p r 2 hp) hp (reg hx) j using 1
    unfold dot rate
    rw [← a]
    ring

end Cert
end
end Sun369

/- Finish -/
namespace Sun369
open Filter Set
open scoped Topology
noncomputable section

namespace Cert
open Horn Finset OMA.S_mo_369569
lemma termEq {n k : ℕ} (hk : k ≤ n) {b d c z : ℝ}
    (hc : c = b*(4/d)) (hz : -c*z = 4/d) (hd : d ≠ 0) :
    term c z (n-k) k =
      1/d^n * (Nat.choose (2*n) n : ℝ) * ((Nat.choose n k : ℝ) *
      (Nat.choose (n+2*k) (2*k) : ℝ) * (Nat.choose (2*k) k : ℝ)*b^(n-k)) := by
  rw [term,hz,hc,mul_pow,← mul_assoc _ (b^(n-k)),mul_assoc _ ((4/d)^(n-k)),← pow_add,Nat.sub_add_cancel hk]
  rw [Nat.cast_choose ℝ (show n ≤ 2*n by omega),Nat.cast_choose ℝ hk,
      Nat.cast_choose ℝ (show 2*k ≤ n+2*k by omega),
      Nat.cast_choose ℝ (show k ≤ 2*k by omega)]
  unfold coef
  rw [Nat.sub_add_cancel hk,show n-k+3*k=n+2*k by omega,
    show 2*n-n=n by omega,show n+2*k-2*k=n by omega,show 2*k-k=k by omega,div_pow]
  field_simp

lemma rowEq {b d c z : ℝ} (hc : c = b*(4/d)) (hz : -c*z = 4/d)
    (hd : d ≠ 0) (a : ℕ) (n : ℕ) :
    row c z n tf + a*row c z n te + a*row c z n td = summand a d b n := by
  unfold row summand
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [termEq h hc hz hd,Nat.cast_sub h]
  unfold tf te td
  ring

theorem ordinary {p : Data} {r : Path} {a : ℕ} {t b d : ℝ}
    (h : Region (p.fn r.c t) (p.fn r.z t))
    (hc : p.fn r.c t = b*(4/d)) (hz : -p.fn r.c t*p.fn r.z t = 4/d)
    (hd : d ≠ 0) :
    Tendsto (fun N => ∑ n ∈ range N, summand a d b n) atTop (𝓝 (total (sol p r) a t)) := by
  let c := p.fn r.c t
  let z := p.fn r.z t
  have u : Summable (fun n => row c z n tf) := (sums h 0).1
  have v : Summable (fun n => row c z n te) := (sums h 1).1
  have w : Summable (fun n => row c z n td) := (sums h 2).1
  have e := (u.hasSum.add (v.hasSum.mul_left (a:ℝ))).add (w.hasSum.mul_left (a:ℝ))
  have f : HasSum (summand a d b) (total (sol p r) a t) := by
    convert! e using 1
    · funext n
      exact (rowEq hc hz hd a n).symm
    · unfold total
      rw [← sum4_eq]
      simp [sum4,wt,sol,wt0,Horn.sum,c,z]
  exact f.tendsto_sum_nat

theorem first : Tendsto (fun N => ∑ n ∈ range N, summand 6 (-1728) (-324) n) atTop
    (𝓝 (24/(25*Real.pi)*Real.sqrt (375+120*Real.sqrt 10))) := by
  have s := fromRows valid1 geo1 match1 b1pos
  rw [← value1 s]
  apply ordinary (Bounds.unpack geo1 (inv_pos.mpr b1pos).le).2.2.2.2
  · rw [spec1.1]; norm_num
  · rw [spec1.1,spec1.2]; norm_num
  · norm_num

theorem second : Tendsto (fun N => ∑ n ∈ range N, summand 4 (-160) (-20) n) atTop
    (𝓝 (Real.sqrt 30/(5*Real.pi)*((5+alpha)/beta))) := by
  have s := fromRows valid0 geo0 match0 b0pos
  rw [← value0 s]
  apply ordinary (Bounds.unpack geo0 (inv_pos.mpr b0pos).le).2.2.2.2
  · rw [spec0.1]; norm_num
  · rw [spec0.1,spec0.2]; norm_num
  · norm_num

end Cert
end
end Sun369

theorem OMA.solution : type_of% @OMA.S_mo_369569.main := by
  exact ⟨Sun369.Cert.first,Sun369.Cert.second⟩
