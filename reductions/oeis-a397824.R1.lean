import OMAStatements.S_oeis_a397824
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A397824. A triangular weight, positivity of the arithmetic
-- factor and real-variable unsmoothing on the critical line.
namespace OMA.R_oeis_a397824_R1
open OMA.S_oeis_a397824 Filter MeasureTheory
open scoped Topology Classical
noncomputable section

/-- A single smoothed asymptotic with a weight vanishing at the endpoint. -/
def H1 : Prop :=
  Tendsto (fun T : ℝ =>
    (∫ t in (0:ℝ)..T, (T-t)*‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖^8) /
    (T^2*Real.log T^16)) atTop (𝓝 (24024/(Nat.factorial 16:ℝ)*c/2))

/-- Positivity of the infinite arithmetic factor. Proved here. -/
def H2 : Prop := 0 < c

lemma local_factor (x : ℝ) (h : 0 < x) (l : x < 1) :
    let v := (1-x)^9*(1+9*x+9*x^2+x^3)
    0 < v ∧ 0 ≤ 1-v ∧ 1-v ≤ 81*x^2 := by
  intro v
  have a : 0 < 1-x := by linarith
  have lower : 1-9*x ≤ (1-x)^9 := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -x by linarith) 9
  have above : 1+9*x+9*x^2+x^3 ≤ (1+x)^9 := by
    rw [← sub_nonneg]
    ring_nf
    positivity
  have small : v ≤ 1 := by
    calc
      _ ≤ (1-x)^9*(1+x)^9 := mul_le_mul_of_nonneg_left above (by positivity)
      _ = ((1-x)*(1+x))^9 := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  have big : 1-81*x^2 ≤ v := by
    calc
      _ = (1-9*x)*(1+9*x) := by ring
      _ ≤ (1-x)^9*(1+9*x) := mul_le_mul_of_nonneg_right lower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg x,pow_pos h 3]) (by positivity)
  exact ⟨by unfold v;positivity,sub_nonneg.mpr small,by linarith⟩

theorem H2_holds : H2 := by
  let f (p : Nat.Primes) := (1-1/(p.val:ℝ))^9 *
    (1+9/(p.val:ℝ)+9/(p.val:ℝ)^2+1/(p.val:ℝ)^3)
  have loc (p : Nat.Primes) : 0 < f p ∧ 0 ≤ 1-f p ∧ 1-f p ≤ 81*(1/(p.val:ℝ)^2) := by
    have q : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have b := local_factor (1/p.val) (by positivity) ((div_lt_one (by linarith)).mpr q)
    simpa only [f,div_pow,one_pow,← mul_div_assoc,mul_one] using b
  have s : Summable (fun p : Nat.Primes => 1-f p) := by
    have q := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).subtype Nat.Prime
    exact Summable.of_nonneg_of_le (fun p => (loc p).2.1) (fun p => (loc p).2.2) (q.mul_left 81)
  have logs : Summable (fun p => Real.log (f p)) := by
    have a := Real.summable_log_one_add_of_summable s.neg
    refine a.congr fun p => ?_
    change Real.log (1 + -(1-f p)) = Real.log (f p)
    rw [← sub_eq_add_neg,sub_sub_cancel]
  change 0 < ∏' p, f p
  rw [← Real.rexp_tsum_eq_tprod (fun p => (loc p).1) logs]
  exact Real.exp_pos _

lemma secants (f : ℝ → ℝ) (cont : Continuous f) (pos : ∀ t, 0 ≤ f t)
    (x y : ℝ) (h : x ≤ y) :
    let F (u : ℝ) := ∫ t in (0:ℝ)..u, f t
    let G (u : ℝ) := ∫ t in (0:ℝ)..u, (u-t)*f t
    (y-x)*F x ≤ G y-G x ∧ G y-G x ≤ (y-x)*F y := by
  intro F G
  have w (u : ℝ) : Continuous (fun t => (u-t)*f t) := by fun_prop
  have split : G y-G x = (y-x)*F x + ∫ t in x..y, (y-t)*f t := by
    have a : (∫ t in (0:ℝ)..x, (y-t)*f t) - G x = (y-x)*F x := by
      unfold G F
      rw [← intervalIntegral.integral_sub ((w y).intervalIntegrable _ _)
        ((w x).intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have b : (∫ t in (0:ℝ)..x, (y-t)*f t) + (∫ t in x..y, (y-t)*f t) = G y :=
      intervalIntegral.integral_add_adjacent_intervals
        ((w y).intervalIntegrable _ _) ((w y).intervalIntegrable _ _)
    linarith
  rw [split]
  constructor
  · exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg h fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (pos t))
  · have ft : F x + (∫ t in x..y, f t) = F y :=
      intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _)
        (cont.intervalIntegrable _ _)
    rw [← ft,mul_add]
    gcongr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h ((w y).intervalIntegrable _ _)
      ((continuous_const.mul cont).intervalIntegrable _ _) fun t ht =>
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (pos t)

lemma scale (G : ℝ → ℝ) (K : ℝ)
    (h : Tendsto (fun T : ℝ => G T / (T^2*Real.log T^16)) atTop (𝓝 (K/2)))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun T : ℝ => G (a*T) / (T^2*Real.log T^16)) atTop (𝓝 (K/2*a^2)) := by
  have ratio : Tendsto (fun T : ℝ => Real.log (a*T)/Real.log T) atTop (𝓝 1) := by
    have t := (Real.tendsto_log_atTop.const_div_atTop (Real.log a)).add_const 1
    rw [zero_add] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 1] with T hT
    rw [Real.log_mul ha.ne' (by linarith),add_div,div_self (Real.log_pos hT).ne']
  have lim := (h.comp (tendsto_id.const_mul_atTop ha)).mul ((ratio.pow 16).const_mul (a^2))
  rw [one_pow,mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 1,(tendsto_id.const_mul_atTop ha).eventually
    (eventually_gt_atTop 1)] with T hT gt
  simp only [Function.comp_apply,id_eq] at gt ⊢
  have t := Real.log_pos hT
  have s := Real.log_pos gt
  field_simp

lemma recover (f : ℝ → ℝ) (cont : Continuous f) (pos : ∀ t, 0 ≤ f t)
    (K : ℝ) (hk : 0 < K)
    (h : Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, (T-t)*f t) /
      (T^2*Real.log T^16)) atTop (𝓝 (K/2))) :
    Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, f t) /
      (T*Real.log T^16)) atTop (𝓝 K) := by
  let F (u : ℝ) := ∫ t in (0:ℝ)..u, f t
  let G (u : ℝ) := ∫ t in (0:ℝ)..u, (u-t)*f t
  change Tendsto (fun T : ℝ => G T/(T^2*Real.log T^16)) atTop (𝓝 (K/2)) at h
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨δ,p,q⟩ := exists_between
      (show 0 < min 1 (2*(K-b)/K) by have := sub_pos.mpr hb; positivity)
    obtain ⟨u,v⟩ := lt_min_iff.mp q
    have t := (h.sub (scale G K h (1-δ) (by linarith))).div_const δ
    have m : b < (K/2 - K/2*(1-δ)^2)/δ := by
      rw [lt_div_iff₀ hk] at v
      rw [lt_div_iff₀ p]
      nlinarith [mul_lt_mul_of_pos_right v p]
    filter_upwards [t.eventually_const_lt m,eventually_gt_atTop 1] with T a ht
    apply a.trans_le
    change (G T/(T^2*Real.log T^16) - G ((1-δ)*T)/(T^2*Real.log T^16))/δ ≤
      F T/(T*Real.log T^16)
    have lp := Real.log_pos ht
    have tp : 0 < T := by linarith
    have sec : G T-G ((1-δ)*T) ≤ (T-(1-δ)*T)*F T :=
      (secants f cont pos ((1-δ)*T) T (by nlinarith)).2
    rw [← sub_div]
    field_simp
    linarith only [sec]
  · intro b hb
    obtain ⟨δ,p,q⟩ := exists_between (show 0 < 2*(b-K)/K by have := sub_pos.mpr hb; positivity)
    have t := ((scale G K h (1+δ) (by positivity)).sub h).div_const δ
    have m : (K/2*(1+δ)^2 - K/2)/δ < b := by
      rw [lt_div_iff₀ hk] at q
      rw [div_lt_iff₀ p]
      nlinarith [mul_lt_mul_of_pos_right q p]
    filter_upwards [t.eventually_lt_const m,eventually_gt_atTop 1] with T a ht
    apply lt_of_le_of_lt _ a
    change F T/(T*Real.log T^16) ≤
      (G ((1+δ)*T)/(T^2*Real.log T^16) - G T/(T^2*Real.log T^16))/δ
    have lp := Real.log_pos ht
    have tp : 0 < T := by linarith
    have sec : ((1+δ)*T-T)*F T ≤ G ((1+δ)*T)-G T :=
      (secants f cont pos T ((1+δ)*T) (by nlinarith)).1
    rw [← sub_div]
    field_simp
    rw [mul_comm (1+δ) T] at sec
    linarith only [sec]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397824.main := by
  intro smooth hc
  unfold H2 at hc
  let s (t : ℝ) := (1/2:ℂ)+(t:ℂ)*Complex.I
  let f (t : ℝ) := ‖riemannZeta (s t)‖^8
  let K := 24024/(Nat.factorial 16:ℝ)*c
  have hk : 0 < K := by unfold K;positivity
  have cont : Continuous f := by
    have u : Continuous (riemannZeta ∘ s) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have ne : s t ≠ 1 := by
        intro e
        have d := congrArg Complex.re e
        norm_num [s,Complex.mul_re] at d
      exact (differentiableAt_riemannZeta ne).continuousAt.comp
        (show Continuous s by unfold s; fun_prop).continuousAt
    exact u.norm.pow 8
  have lim := (recover f cont (fun t => by unfold f;positivity) K hk smooth).div_const K
  rw [div_self hk.ne'] at lim
  apply lim.congr'
  filter_upwards with T
  change (∫ t in (0:ℝ)..T, f t)/(T*Real.log T^16)/K =
    (∫ t in (0:ℝ)..T, f t)/(K*T*Real.log T^16)
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end OMA.R_oeis_a397824_R1
