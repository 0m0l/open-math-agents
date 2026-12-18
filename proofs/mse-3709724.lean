import OMAStatements.S_mse_3709724

/-! The value 7/48 at n=4 was reported by vengy in the source answer.
We prove it by centering the factors and controlling the logarithm and
exponential Taylor remainders.
Source answer: https://math.stackexchange.com/a/5145729
-/

namespace OMA.S_mse_3709724
open Filter Real Finset
open scoped Topology

private noncomputable def logPoly (t : ℝ) := t - t^2/2 + t^3/3 - t^4/4
private noncomputable def logRem (t : ℝ) := (Real.log (1+t)-logPoly t)/t^4

private lemma log_rem_tendsto : Tendsto logRem (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 2*|t|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (continuous_abs.tendsto (0:ℝ))
  apply squeeze_zero_norm' _ ht
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0 : ℝ) < 1/2)] with t ht
  have h : |t| < 1/2 := by simpa [Real.dist_eq] using ht
  by_cases h0 : t=0
  · simp [h0, logRem]
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -t) (by simpa using (lt_trans h (by norm_num : (1:ℝ)/2 < 1))) 4
  norm_num [Finset.sum_range_succ] at hlog
  have hh : |Real.log (1+t)-logPoly t| ≤ |t|^5/(1-|t|) := by
    convert! hlog using 2
    dsimp [logPoly]
    ring
  rw [Real.norm_eq_abs, logRem, abs_div, abs_pow, div_le_iff₀ (by positivity : 0 < |t|^4)]
  apply hh.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|t|)]
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg t) 5) (show 0 ≤ 1-2*|t| by linarith)]

private noncomputable def weightedRem (t : ℝ) := (1+t)*logRem t - t/4

private lemma weighted_rem_tendsto : Tendsto weightedRem (𝓝 0) (𝓝 0) := by
  unfold weightedRem
  convert! (((tendsto_const_nhds (x := (1:ℝ))).add tendsto_id).mul log_rem_tendsto).sub
    (tendsto_id.div_const 4) using 1
  norm_num

private lemma weighted_expansion (t : ℝ) :
    (1+t)*Real.log (1+t) =
      t+t^2/2-t^3/6+t^4/12+t^4*weightedRem t := by
  by_cases h : t=0
  · simp [h]
  unfold weightedRem logRem logPoly
  field_simp
  ring

private noncomputable def expRem (u : ℝ) := (Real.exp u - (1+u+u^2/2))/u^2

private lemma exp_rem_tendsto : Tendsto expRem (𝓝 0) (𝓝 0) := by
  unfold expRem
  simpa [Finset.sum_range_succ] using
    (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero

private lemma exp_expansion (u : ℝ) :
    Real.exp u = 1+u+u^2*(1/2+expRem u) := by
  by_cases h : u=0
  · simp [h]
  unfold expRem
  field_simp
  ring

private noncomputable def weightedLog (y : ℝ) := (1+y)*Real.log (1+y)
/-- With t = 1/(2x+3), the four factors divided by their mean are
1−3t, 1−t, 1+t and 1+3t. Their average weighted logarithm is even. -/
private noncomputable def centerLog (t : ℝ) :=
  (weightedLog (-3*t) + weightedLog (-t) + weightedLog t + weightedLog (3*t))/4
private noncomputable def fourth (t : ℝ) :=
  41/12 + (81*weightedRem (-3*t) + weightedRem (-t) + weightedRem t + 81*weightedRem (3*t))/4
private noncomputable def second (t : ℝ) := 5/2 + t^2*fourth t

/-- Odd powers cancel in the four-factor average. -/
private lemma center_expansion (t : ℝ) : centerLog t = t^2*second t := by
  unfold centerLog weightedLog second fourth
  rw [weighted_expansion, weighted_expansion, weighted_expansion, weighted_expansion]
  ring

private lemma fourth_tendsto : Tendsto fourth (𝓝 0) (𝓝 (41/12)) := by
  have h₁ : Tendsto (fun t : ℝ => -3*t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-3:ℝ))).mul (tendsto_id (α := ℝ) (x := 𝓝 0))
  have h₂ : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  have h₃ : Tendsto (fun t : ℝ => 3*t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).mul (tendsto_id (α := ℝ) (x := 𝓝 0))
  have he₁ := weighted_rem_tendsto.comp h₁
  have he₂ := weighted_rem_tendsto.comp h₂
  have he₃ := weighted_rem_tendsto.comp h₃
  unfold fourth
  convert! tendsto_const_nhds.add
    (((((he₁.const_mul 81).add he₂).add weighted_rem_tendsto).add (he₃.const_mul 81)).div_const 4)
    using 1
  norm_num [Function.comp_def]

private lemma second_tendsto : Tendsto second (𝓝 0) (𝓝 (5/2)) := by
  unfold second
  convert! tendsto_const_nhds.add ((tendsto_id.pow 2).mul fourth_tendsto) using 1
  norm_num

private lemma center_tendsto : Tendsto centerLog (𝓝 0) (𝓝 0) := by
  simp_rw [show centerLog=(fun t : ℝ => t^2*second t) from funext center_expansion]
  convert! (tendsto_id.pow 2).mul second_tendsto using 1
  norm_num

private noncomputable def correction (t : ℝ) :=
  fourth t + (second t)^2 * (1/2+expRem (centerLog t))
private noncomputable def slope (t : ℝ) := 5/2+t^2*correction t

private lemma correction_tendsto : Tendsto correction (𝓝 0) (𝓝 (157/24)) := by
  unfold correction
  convert! fourth_tendsto.add ((second_tendsto.pow 2).mul
    (tendsto_const_nhds.add (exp_rem_tendsto.comp center_tendsto))) using 1
  norm_num
private lemma slope_tendsto : Tendsto slope (𝓝 0) (𝓝 (5/2)) := by
  unfold slope
  convert! tendsto_const_nhds.add ((tendsto_id.pow 2).mul correction_tendsto) using 1
  norm_num

private lemma center_exp (t : ℝ) : Real.exp (centerLog t) = 1+t^2*slope t := by
  rw [exp_expansion]
  unfold slope correction
  rw [center_expansion t]
  unfold second
  ring

/-- After the constant and quadratic terms cancel, division by 16t⁴
leaves a continuous expression at zero. -/
private noncomputable def centeredGap (t : ℝ) :=
  (-4*correction t+6*(slope t)^2-4*t^2*(slope t)^3+t^4*(slope t)^4-9)/16

private lemma centered_gap_eq (t : ℝ) (ht : t ≠ 0) :
    ((2-Real.exp (centerLog t))^4 - (1-9*t^2)*(1-t^2))/(16*t^4) = centeredGap t := by
  rw [center_exp]
  unfold centeredGap slope
  field_simp
  ring

private lemma centered_gap_tendsto : Tendsto centeredGap (𝓝 0) (𝓝 (7/48)) := by
  unfold centeredGap
  convert! (((((correction_tendsto.const_mul (-4)).add ((slope_tendsto.pow 2).const_mul 6)).sub
    (((tendsto_id.pow 2).const_mul 4).mul (slope_tendsto.pow 3))).add
    ((tendsto_id.pow 4).mul (slope_tendsto.pow 4))).sub tendsto_const_nhds).div_const 16 using 1
  norm_num

private lemma gamma_four (x : ℝ) (hx : 0 < x) :
    Real.Gamma (x+4) / Real.Gamma x = x*(x+1)*(x+2)*(x+3) := by
  have h1 := Real.Gamma_add_one hx.ne'
  have h2 := Real.Gamma_add_one (show x+1 ≠ 0 by linarith)
  have h3 := Real.Gamma_add_one (show x+2 ≠ 0 by linarith)
  have h4 := Real.Gamma_add_one (show x+3 ≠ 0 by linarith)
  rw [show x+4=x+3+1 by ring,h4,show x+3=x+2+1 by ring,h3,show x+2=x+1+1 by ring,h2,h1]
  field_simp [(Real.Gamma_pos_of_pos hx).ne']

private lemma four_means (a b c d W : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    ((a^a*b^b*c^c*d^d : ℝ) ^ (1/W)) =
      Real.exp ((a*Real.log a+b*Real.log b+c*Real.log c+d*Real.log d)/W) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow ha, Real.log_rpow hb, Real.log_rpow hc, Real.log_rpow hd]
  congr 1
  ring

private lemma normalizing (x : ℝ) (hx : 0 < x) :
    upper 4 x - Real.Gamma (x+4)/Real.Gamma x = centeredGap (1/(2*x+3)) := by
  let t := 1/(2*x+3)
  let c := x+3/2
  have hc : 0 < c := by dsimp [c]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hct : 2*c*t=1 := by dsimp [c,t]; field_simp
  have e0 : x=c*(1+(-3*t)) := by dsimp [c] at hct ⊢; nlinarith
  have e1 : x+1=c*(1+(-t)) := by dsimp [c] at hct ⊢; nlinarith
  have e2 : x+2=c*(1+t) := by dsimp [c] at hct ⊢; nlinarith
  have e3 : x+3=c*(1+3*t) := by dsimp [c] at hct ⊢; nlinarith
  have wlog (s : ℝ) (hs : 0 < c*(1+s)) :
      (c*(1+s))*Real.log (c*(1+s)) = c*((1+s)*Real.log c+weightedLog s) := by
    rw [Real.log_mul hc.ne' (pos_of_mul_pos_right hs hc.le).ne']
    unfold weightedLog
    ring
  have wmean : ((x^x*(x+1)^(x+1)*(x+2)^(x+2)*(x+3)^(x+3) : ℝ) ^ (1/(4*c))) =
      c*Real.exp (centerLog t) := by
    rw [four_means _ _ _ _ _ hx (by linarith) (by linarith) (by linarith)]
    conv_rhs => rw [← Real.exp_log hc, ← Real.exp_add]
    congr 1
    have h0 := wlog (-3*t) (by rwa [←e0])
    have h1 := wlog (-t) (by rw [←e1]; linarith)
    have h2 := wlog t (by rw [←e2]; linarith)
    have h3 := wlog (3*t) (by rw [←e3]; linarith)
    rw [←e0] at h0
    rw [←e1] at h1
    rw [←e2] at h2
    rw [←e3] at h3
    rw [h0,h1,h2,h3]
    unfold centerLog
    field_simp
    ring
  have hu : upper 4 x = (c*(2-Real.exp (centerLog t)))^4 := by
    unfold upper
    norm_num [Finset.prod_range_succ, show weightSum 4 x = 4*c by norm_num [weightSum,c]; ring]
    norm_num at wmean
    rw [wmean]
    ring
  rw [hu,gamma_four x hx, ← centered_gap_eq t ht.ne']
  calc
    _ = c^4*((2-Real.exp (centerLog t))^4 - (1-9*t^2)*(1-t^2)) := by
      rw [e1,e2,e3,e0]
      ring
    _ = _ := by
      apply (eq_div_iff (by positivity : 16*t^4 ≠ 0)).2
      have hfac : c^4*(16*t^4) = 1 := by
        calc
          c^4*(16*t^4) = (2*c*t)^4 := by ring
          _ = 1 := by rw [hct]; norm_num
      linear_combination ((2-Real.exp (centerLog t))^4 - (1-9*t^2)*(1-t^2))*hfac

/-- Vengy reported this constant in the source answer. Centering at x+3/2
and retaining fourth-order terms gives a proof of the limit. -/
theorem gap_four_tendsto : Tendsto
    (fun x : ℝ => upper 4 x - Real.Gamma (x+4)/Real.Gamma x) atTop (𝓝 (7/48)) := by
  have htop : Tendsto (fun x : ℝ => 2*x+3) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    change x ≤ 2*x+3
    linarith
  have ht : Tendsto (fun x : ℝ => 1/(2*x+3)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp htop
  apply (centered_gap_tendsto.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (normalizing x hx).symm

end OMA.S_mse_3709724

open OMA.S_mse_3709724 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3709724.main) := by
  intro h
  have hzero := h.2 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hzero
  have hcontra := tendsto_nhds_unique gap_four_tendsto hzero
  norm_num at hcontra
