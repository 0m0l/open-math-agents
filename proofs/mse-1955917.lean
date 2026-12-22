import OMAStatements.S_mse_1955917

open Real

-- The normalization and cyclic reduction follow the Math Stack Exchange answer
-- at https://math.stackexchange.com/a/5141397. The first Lean proof is by MMexicann in PR #35200.
-- The scalar estimate follows by differentiating and using `u ≤ sinh u` for `u ≥ 0`.

namespace OMA.Mse1955917

private lemma scalarShape (L : ℝ) (hL : 0 < L) :
    (L-(1-exp (-L)))*(1+exp (-L)*L) ≤ (1-exp (-L))*L := by
  let F (u : ℝ) := exp u - u * exp (-u) - 1 - u^2
  have hD (u : ℝ) : HasDerivAt F (2*(sinh u-u)+u*exp (-u)) u := by
    have hneg : HasDerivAt (fun v : ℝ => -v) (-1) u := (hasDerivAt_id u).neg
    have h := (((hasDerivAt_exp u).sub ((hasDerivAt_id u).mul
      ((hasDerivAt_exp (-u)).comp u hneg))).sub_const 1).sub ((hasDerivAt_id u).pow 2)
    let d := exp u - (1*exp (-u)+u*(exp (-u)*(-1))) - (2 : ℝ)*u^1*1
    change HasDerivAt F d u at h
    have hd : d = 2*(sinh u-u)+u*exp (-u) := by unfold d; rw [sinh_eq]; ring
    exact hd ▸ h
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hD u).continuousAt.continuousWithinAt)
      (fun u _ => (hD u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 ≤ u := (show 0 < u from hu).le
    rw [(hD u).deriv]
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (self_le_sinh_iff.mpr hu')))
      (mul_nonneg hu' (exp_pos _).le)
  have hF := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) hL.le hL.le
  have hexp : 1+L^2+L*exp (-L) ≤ exp L := by
    simp [F] at hF
    linarith
  have hp := mul_le_mul_of_nonneg_left hexp (exp_pos (-L)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hp
  nlinarith only [hp]

private lemma twiceMulLogLeSqSubOne (c : ℝ) (hc : 1 ≤ c) :
    2 * (c * log c) ≤ c ^ 2 - 1 := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have h := self_le_sinh_iff.mpr (log_nonneg hc)
  rw [sinh_log hc'] at h
  have hm := mul_le_mul_of_nonneg_left h hc'.le
  have hi : c * c⁻¹ = 1 := mul_inv_cancel₀ hc'.ne'
  nlinarith only [hm, hi]

private lemma pairBound
    (x c t : ℝ) (hx : 0 < x) (hc : 0 < c) (ht : 0 < t) (htx : t ≤ 2 * x)
    (h : c * log c + t * log x = 0) :
    (x - 1) * (c + t - 1) ≤ t * log x := by
  by_cases hbig : 1 ≤ x
  · have hlog : x - 1 - log x ≤ (x - 1) * log x := by
      nlinarith only [self_sub_one_le_mul_log hx.le]
    have htlog := mul_le_mul_of_nonneg_left hlog ht.le
    have hclog := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hc.le)
      (sub_nonneg.mpr hbig)
    have hmul := congrArg (fun v : ℝ => (x - 1) * v) h
    nlinarith only [htlog, hclog, hmul]
  · have hsmall : x < 1 := lt_of_not_ge hbig
    let L := -log x
    have hL : 0 < L := neg_pos.mpr (log_neg hx hsmall)
    have hxL : exp (-L) = x := by
      simpa only [L, neg_neg] using exp_log hx
    have htLc : t * L = c * log c := by
      dsimp [L]
      linarith [h]
    have hclog : 0 < log c := by
      by_contra! hnot
      have hnon := mul_nonpos_of_nonneg_of_nonpos hc.le hnot
      linarith [mul_pos ht hL]
    have hc1 : 1 < c := (log_pos_iff hc.le).mp hclog
    have hclimit : c - 1 ≤ 2 * x * L := calc
      c - 1 ≤ c * log c := self_sub_one_le_mul_log hc.le
      _ = t * L := htLc.symm
      _ ≤ 2 * x * L := mul_le_mul_of_nonneg_right htx hL.le
    have htbound : t * L ≤ (c - 1) * (1 + x * L) := by
      have h := mul_le_mul_of_nonneg_left (show (c-1)/2 ≤ x*L by linarith only [hclimit])
        (sub_nonneg.mpr hc1.le)
      nlinarith only [htLc, twiceMulLogLeSqSubOne c hc1.le, h]
    have hden : 0 < 1 + x * L := by linarith [mul_nonneg hx.le hL.le]
    have hm := scalarShape L hL
    rw [hxL] at hm
    have hgap : t * (L - (1 - x)) ≤ (1 - x) * (c - 1) := by
      apply (mul_le_mul_iff_of_pos_right hden).mp
      nlinarith only [mul_le_mul_of_nonneg_left hm ht.le,
        mul_le_mul_of_nonneg_left htbound (sub_nonneg.mpr hsmall.le)]
    dsimp [L] at hgap
    nlinarith only [hgap]

private theorem pairMean_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ 2 * exp ((a * log a + b * log b) / (a + b)) := by
  have hsum : 0 < a + b := add_pos ha hb
  have hmid : 0 < (a + b) / 2 := by positivity
  have hj := Real.convexOn_mul_log.2 (show a ∈ Set.Ici (0 : ℝ) from ha.le)
    (show b ∈ Set.Ici (0 : ℝ) from hb.le)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hm] at hj
  change (a + b) / 2 * log ((a + b) / 2) ≤
    (1 / 2) * (a * log a) + (1 / 2) * (b * log b) at hj
  have hlog : log ((a + b) / 2) ≤ (a * log a + b * log b) / (a + b) := by
    apply (le_div_iff₀ hsum).2
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [exp_log hmid] at hexp
  linarith

private noncomputable def logMean2 (a b : ℝ) : ℝ :=
  (a * log a + b * log b) / (a + b)

private noncomputable def logMean3 (a b c : ℝ) : ℝ :=
  (a * log a + b * log b + c * log c) / (a + b + c)

private theorem mean2_rpow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a ^ a * b ^ b) ^ (1 / (a + b)) = exp (logMean2 a b) := by
  have ha' := rpow_pos_of_pos ha a
  have hb' := rpow_pos_of_pos hb b
  rw [← exp_log (rpow_pos_of_pos (mul_pos ha' hb') _),
    log_rpow (mul_pos ha' hb'), log_mul ha'.ne' hb'.ne',
    log_rpow ha, log_rpow hb]
  simp [logMean2, div_eq_mul_inv, mul_comm]

private theorem mean3_rpow (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a ^ a * b ^ b * c ^ c) ^ (1 / (a + b + c)) = exp (logMean3 a b c) := by
  have ha' := rpow_pos_of_pos ha a
  have hb' := rpow_pos_of_pos hb b
  have hc' := rpow_pos_of_pos hc c
  have hab' := mul_pos ha' hb'
  rw [← exp_log (rpow_pos_of_pos (mul_pos hab' hc') _),
    log_rpow (mul_pos hab' hc'), log_mul hab'.ne' hc'.ne',
    log_mul ha'.ne' hb'.ne', log_rpow ha, log_rpow hb, log_rpow hc]
  simp [logMean3, div_eq_mul_inv, mul_comm]

private theorem logMean2_scale (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    logMean2 (a / g) (b / g) = logMean2 a b - log g := by
  unfold logMean2
  rw [log_div ha.ne' hg.ne', log_div hb.ne' hg.ne']
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hdiv : a / g + b / g ≠ 0 := (add_pos (div_pos ha hg) (div_pos hb hg)).ne'
  field_simp [hg.ne', hab, hdiv]
  ring

private theorem normalized_log_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let g := exp (logMean3 a b c)
    (a / g) * log (a / g) + (b / g) * log (b / g) +
      (c / g) * log (c / g) = 0 := by
  dsimp only
  have hg := exp_pos (logMean3 a b c)
  rw [log_div ha.ne' hg.ne', log_div hb.ne' hg.ne', log_div hc.ne' hg.ne',
    log_exp]
  unfold logMean3
  have hs : a + b + c ≠ 0 := (add_pos (add_pos ha hb) hc).ne'
  field_simp [hg.ne', hs]
  ring


private theorem pair_step (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * log a + b * log b + c * log c = 0) :
    (exp (logMean2 a b) - 1) * (a + b + c - 1) ≤ a * log a + b * log b := by
  let x := exp (logMean2 a b)
  let t := a + b
  have hx : 0 < x := exp_pos _
  have ht : 0 < t := add_pos ha hb
  have htx : t ≤ 2 * x := pairMean_lower a b ha hb
  have hlog : t * log x = a * log a + b * log b := by
    dsimp [t, x, logMean2]
    rw [log_exp]
    field_simp [(add_pos ha hb).ne']
  have hnormal : c * log c + t * log x = 0 := by rw [hlog]; linarith
  calc
    (x - 1) * (a + b + c - 1) = (x - 1) * (c + t - 1) := by dsimp [t]; ring
    _ ≤ t * log x := pairBound x c t hx hc ht htx hnormal
    _ = a * log a + b * log b := hlog

private theorem normalized_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * log a + b * log b + c * log c = 0) :
    exp (logMean2 a b) + exp (logMean2 b c) + exp (logMean2 c a) ≤ 3 := by
  have hs : 0 < a + b + c - 1 := by
    by_contra! hle
    have ha' := mul_neg_of_pos_of_neg ha (log_neg ha (by linarith))
    have hb' := mul_neg_of_pos_of_neg hb (log_neg hb (by linarith))
    have hc' := mul_neg_of_pos_of_neg hc (log_neg hc (by linarith))
    linarith
  have hab := pair_step a b c ha hb hc h
  have hbc := pair_step b c a hb hc ha (by linarith)
  have hca := pair_step c a b hc ha hb (by linarith)
  refine sub_nonpos.mp (nonpos_of_mul_nonpos_left ?_ hs)
  nlinarith only [hab, hbc, hca, h]

theorem weighted_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 * (a ^ a * b ^ b * c ^ c) ^ (1 / (a + b + c)) ≥
      (a ^ a * b ^ b) ^ (1 / (a + b)) + (b ^ b * c ^ c) ^ (1 / (b + c)) +
      (c ^ c * a ^ a) ^ (1 / (c + a)) := by
  rw [mean3_rpow a b c ha hb hc, mean2_rpow a b ha hb, mean2_rpow b c hb hc,
    mean2_rpow c a hc ha]
  let g := exp (logMean3 a b c)
  have hg : 0 < g := exp_pos _
  have hn := normalized_bound (a / g) (b / g) (c / g)
    (div_pos ha hg) (div_pos hb hg) (div_pos hc hg) (normalized_log_sum a b c ha hb hc)
  rw [logMean2_scale a b g ha hb hg, logMean2_scale b c g hb hc hg,
    logMean2_scale c a g hc ha hg] at hn
  simp only [exp_sub, exp_log hg] at hn
  rw [← add_div, ← add_div, div_le_iff₀ hg] at hn
  exact hn

end OMA.Mse1955917

theorem OMA.solution : type_of% @OMA.S_mse_1955917.main := by
  exact OMA.Mse1955917.weighted_bound
