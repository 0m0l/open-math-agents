import OMAStatements.S_arxiv_2509_07788

/-! Integer moments of the zeta derivative, via a common shift on one circle.
Credit: @ordinarybob. The diagonal model is the specialization of Theorem 4
of Hughes and Pearce-Crump, arXiv:2509.07792, to equal real-direction shifts.
Its comparison with actual zeta values is the open assertion H1. -/

namespace OMA.R_arxiv_2509_07788_R1

open OMA.S_arxiv_2509_07788 Filter Metric Set
open scoped Topology BigOperators

private noncomputable def scale (T : ℝ) := Real.log (T / (2 * Real.pi))

private theorem zerosFinite (T : ℝ) : (criticalZeros T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
  intro z hz
  rcases hz with ⟨hz, hr, hr', hi, hi'⟩
  refine ⟨?_, hz⟩
  rw [mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr, abs_of_pos hi] at h
  linarith [le_abs_self T]

private noncomputable def zeros (T : ℝ) := (zerosFinite T).toFinset

private theorem mem_zeros {T : ℝ} {z : ℂ} (hz : z ∈ zeros T) : z ∈ criticalZeros T := by
  simpa [zeros] using hz

/-- At every positive integer moment, counting each zero once gives exactly the
same numerator. A zero with nonzero derivative has analytic order one. -/
theorem moment_distinct (T : ℝ) {k : ℕ} (hk : 0 < k) :
    moment T k = (∑ᶠ z ∈ criticalZeros T, (deriv riemannZeta z) ^ k) /
      (totalMultiplicity T : ℂ) := by
  unfold moment
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosFinite T),
    finsum_mem_eq_finite_toFinset_sum _ (zerosFinite T)]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := mem_zeros (T := T) (z := z) hz
  by_cases hd : deriv riemannZeta z = 0
  · simp [hd, zero_pow hk.ne']
  · have hzone : z ≠ 1 := by
      intro he
      have hi := hz'.2.2.2.1
      simp [he] at hi
    have ha := analyticOn_riemannZeta z hzone
    have ho := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz'.1 hd
    simp [OMA.S_arxiv_2509_07788.multiplicity, ho]

/-- The ordinary, multiplicity-weighted moment with all shifts equal. -/
private noncomputable def shifted (T : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  (∑ z ∈ zeros T, (multiplicity z : ℂ) * riemannZeta (z + w / (scale T : ℂ)) ^ k) /
    (totalMultiplicity T : ℂ)

/-- The proposed shifted moment is w^(n+1) times this analytic profile.
The m-th coefficient equals (-1)^m binom(n+m,m)/(n+m+2)!. -/
private noncomputable def profile (n : ℕ) (w : ℂ) : ℂ :=
  ∑' m : ℕ, (-w) ^ m / (m.factorial : ℂ) / (n.factorial : ℂ) /
    (↑(n+m+1) : ℂ) / (↑(n+m+2) : ℂ)

/-- This alternative needs only bounded average size on the circle and limits
of ordinary zeta values on any sequence of nonzero shifts tending to zero. -/
private def sampledShiftEstimate (n : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    Real.circleAverage (fun w => ‖shifted T (n+1) w‖) 0 1 ≤ C) ∧
  ∃ s a : ℕ → ℂ, (∀ j, s j ≠ 0) ∧ Tendsto s atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 (1 / ((n+2).factorial : ℂ))) ∧
    ∀ j : ℕ, Tendsto
      (fun T : ℝ => shifted T (n+1) (s j) / (s j) ^ (n+1)) atTop (𝓝 (a j))

private noncomputable def expTerm (w : ℂ) (m : ℕ) : ℂ := (-w)^m / (m.factorial : ℂ)

private lemma expTermSum (w : ℂ) : HasSum (expTerm w) (Complex.exp (-w)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (-w)

private noncomputable def betaTerm (n : ℕ) (w : ℂ) (m : ℕ) :=
  expTerm w m / (↑(n+m+1) : ℂ)

private lemma betaTermSummable (n : ℕ) (w : ℂ) : Summable (betaTerm n w) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖)
  intro m
  have h : (1:ℝ) ≤ ↑(n+m+1) := by exact_mod_cast (by omega : 1 ≤ n+m+1)
  simp only [betaTerm, expTerm, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  exact div_le_self (by positivity) h

private noncomputable def betaMoment (n : ℕ) (w : ℂ) := ∑' m, betaTerm n w m

private lemma exp_shift (w : ℂ) (m : ℕ) :
    (↑(m+1) : ℂ) * expTerm w (m+1) = -w * expTerm w m := by
  unfold expTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp

private lemma beta_zero (w : ℂ) : w * betaMoment 0 w = 1 - Complex.exp (-w) := by
  have hs := (expTermSum w).summable.sum_add_tsum_nat_add 1
  rw [(expTermSum w).tsum_eq] at hs
  simp [expTerm] at hs
  unfold betaMoment
  rw [← tsum_mul_left]
  have h (m : ℕ) : w * betaTerm 0 w m = -(expTerm w (m+1)) := by
    have hp := exp_shift w m
    simp [betaTerm]
    have hpos : (↑(m+1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m+1 ≠ 0)
    field_simp [hpos]
    push_cast at hp ⊢
    linear_combination hp
  simp_rw [h]
  rw [tsum_neg]
  change 1 + (∑' m, expTerm w (m+1)) = Complex.exp (-w) at hs
  linear_combination -hs

private lemma beta_succ (n : ℕ) (w : ℂ) :
    w * betaMoment (n+1) w = (↑(n+1) : ℂ) * betaMoment n w - Complex.exp (-w) := by
  let f (m : ℕ) := (↑(n+1) : ℂ) * betaTerm n w m - expTerm w m
  have hsum : HasSum f ((↑(n+1) : ℂ) * betaMoment n w - Complex.exp (-w)) :=
    ((betaTermSummable n w).hasSum.mul_left _).sub (expTermSum w)
  have hs := hsum.summable.sum_add_tsum_nat_add 1
  rw [hsum.tsum_eq, Finset.sum_range_one] at hs
  have h0 : f 0 = 0 := by
    dsimp [f, betaTerm, expTerm]
    simp [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [h0, zero_add] at hs
  rw [← hs]
  unfold betaMoment
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have hp := exp_shift w m
  dsimp [f, betaTerm]
  have hden : (↑(n+1+m+1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1+m+1 ≠ 0)
  have he : n+(m+1)+1 = n+1+m+1 := by omega
  rw [he]
  field_simp [hden]
  push_cast at hp ⊢
  linear_combination hp

private noncomputable def expPoly (n : ℕ) (w : ℂ) :=
  ∑ j ∈ Finset.range (n+1), w^j / (j.factorial : ℂ)

private lemma beta_formula (n : ℕ) (w : ℂ) :
    w^(n+1) * betaMoment n w = (n.factorial : ℂ) * (1 - Complex.exp (-w) * expPoly n w) := by
  induction n with
  | zero => simpa [expPoly] using beta_zero w
  | succ n ih =>
    have hb := beta_succ n w
    have hpoly : expPoly (n+1) w = expPoly n w + w^(n+1) / ((n+1).factorial : ℂ) :=
      Finset.sum_range_succ _ _
    rw [hpoly, Nat.factorial_succ, Nat.cast_mul]
    have hne : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    linear_combination (norm := (field_simp [hne, hnf]; ring))
      w^(n+1) * hb + (↑(n+1) : ℂ) * ih

private lemma profile_beta (n : ℕ) (w : ℂ) :
    profile n w = (betaMoment n w - betaMoment (n+1) w) / (n.factorial : ℂ) := by
  unfold profile betaMoment
  rw [← (betaTermSummable n w).tsum_sub (betaTermSummable (n+1) w), ← tsum_div_const]
  apply tsum_congr
  intro m
  unfold betaTerm expTerm
  have ha : (↑(n+m+1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n+m+1 ≠ 0)
  have hb : (↑(n+m+2) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n+m+2 ≠ 0)
  rw [show n+1+m+1 = n+m+2 by omega]
  field_simp [ha,hb]
  push_cast
  ring

/-- The shifted model has a finite elementary expression at every nonzero
argument. Multiplication by w also makes the equality valid at zero. -/
theorem profile_elementary (n : ℕ) (w : ℂ) :
    w^(n+2) * profile n w =
      w - (↑(n+1) : ℂ) + Complex.exp (-w) *
        ((↑(n+1) : ℂ) * expPoly (n+1) w - w * expPoly n w) := by
  rw [profile_beta]
  have h0 := beta_formula n w
  have h1 := beta_formula (n+1) w
  rw [Nat.factorial_succ, Nat.cast_mul] at h1
  have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hnf]
  linear_combination w * h0 - h1

/-- The diagonal shifted-moment prediction on the unit circle. -/
private noncomputable def expected (n : ℕ) (w : ℂ) : ℂ :=
  (w - (↑(n+1) : ℂ) + Complex.exp (-w) *
    ((↑(n+1) : ℂ) * expPoly (n+1) w - w * expPoly n w)) / w

private lemma expected_eq {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    expected n w = w ^ (n+1) * profile n w := by
  unfold expected
  apply (div_eq_iff hw).2
  simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using (profile_elementary n w).symm

/-- At each positive integer moment, either prove the boundary comparison
with this elementary function or establish the boundedness and sampled
shift limits described in sampledShiftEstimate. -/
def H1 : Prop := RiemannHypothesis → ∀ n : ℕ,
  Tendsto (fun T : ℝ => Real.circleAverage
    (fun w => ‖shifted T (n+1) w - expected n w‖) 0 1) atTop (𝓝 0) ∨ sampledShiftEstimate n

def H2 : Prop := ∀ n : ℕ, DifferentiableOn ℂ (profile n) (ball 0 2) ∧
  profile n 0 = 1 / ((n+2).factorial : ℂ)

theorem profile_checked : H2 := by
  intro n
  constructor
  · apply Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial 2)
    · intro m
      fun_prop
    · exact isOpen_ball
    · intro m w hw
      have hn : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have ha : 1 ≤ (↑(n+m+1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n+m+1)
      have hb : 1 ≤ (↑(n+m+2) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n+m+2)
      have hw' : ‖w‖ ≤ 2 := (by simpa [mem_ball] using hw : ‖w‖ < 2).le
      simp only [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      calc
        _ ≤ ‖w‖ ^ m / (m.factorial : ℝ) / n.factorial / (n+m+1 : ℕ) :=
          div_le_self (by positivity) hb
        _ ≤ ‖w‖ ^ m / (m.factorial : ℝ) / n.factorial := div_le_self (by positivity) ha
        _ ≤ ‖w‖ ^ m / (m.factorial : ℝ) := div_le_self (by positivity) hn
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw' m) (by positivity)
  · unfold profile
    rw [tsum_eq_single 0]
    · simp [Nat.factorial_succ, Nat.cast_add, Nat.cast_one]
      ring
    · intro m hm
      simp [zero_pow hm]

private noncomputable def quotient (T : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  (∑ z ∈ zeros T, (multiplicity z : ℂ) *
    (dslope (fun u : ℂ => riemannZeta (z + u / (scale T : ℂ))) 0 w) ^ k) /
    (totalMultiplicity T : ℂ)

private theorem avoidsPole : ∀ᶠ T : ℝ in atTop, ∀ z ∈ zeros T, ∀ w ∈ ball (0 : ℂ) 2,
    z + w / (scale T : ℂ) ≠ 1 := by
  have ho := isClosed_riemannZetaZeros.isOpen_compl
  have hone : (1 : ℂ) ∈ riemannZetaZerosᶜ := riemannZeta_one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 1 hone
  have ht : Tendsto scale atTop atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi))
  filter_upwards [ht.eventually_gt_atTop (2 / δ)] with T hT
  intro z hz w hw he
  have hL : 0 < scale T := lt_trans (by positivity : 0 < 2 / δ) hT
  have hw' : ‖w‖ < 2 := by simpa [mem_ball] using hw
  have hdist : dist z 1 < δ := by
    rw [← he, dist_eq_norm]
    have hsub : z - (z + w / (scale T : ℂ)) = -(w / (scale T : ℂ)) := by ring
    rw [hsub, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    apply (div_lt_iff₀ hL).2
    linarith [(div_lt_iff₀ hδ).1 hT]
  exact hball (Metric.mem_ball.mpr hdist) (mem_zeros hz).1

private theorem quotient_diff {T : ℝ}
    (hpole : ∀ z ∈ zeros T, ∀ w ∈ ball (0 : ℂ) 2, z + w / (scale T : ℂ) ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (quotient T k) (ball 0 2) := by
  classical
  apply DifferentiableOn.div_const
  apply DifferentiableOn.fun_sum
  intro z hz
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.pow
  apply (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num : (0:ℝ) < 2))).2
  intro w hw
  exact (differentiableAt_riemannZeta (hpole z hz w hw)).comp_differentiableWithinAt w (by fun_prop)

private theorem quotient_zero (T : ℝ) (k : ℕ) :
    quotient T k 0 = moment T k / (scale T : ℂ) ^ k := by
  classical
  unfold quotient moment
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosFinite T)]
  have hd (z : ℂ) (hz : z ∈ zeros T) :
      dslope (fun u : ℂ => riemannZeta (z + u / (scale T : ℂ))) 0 0 =
        deriv riemannZeta z / (scale T : ℂ) := by
    rw [dslope_same]
    have ha : HasDerivAt (fun u : ℂ => z + u / (scale T : ℂ)) (1 / (scale T : ℂ)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).div_const _).const_add z
    have hz' : z ≠ 1 := by
      have h : z ∈ criticalZeros T := mem_zeros hz
      intro he
      have hil : 0 < z.im := h.2.2.2.1
      simp [he] at hil
    have hdZ : HasDerivAt riemannZeta (deriv riemannZeta z) (z + 0 / (scale T : ℂ)) := by
      simpa using (differentiableAt_riemannZeta hz').hasDerivAt
    simpa [div_eq_mul_inv, Function.comp_def] using (hdZ.comp 0 ha).deriv
  have hsum :
      (∑ z ∈ zeros T, (multiplicity z : ℂ) *
        dslope (fun u : ℂ => riemannZeta (z + u / (scale T : ℂ))) 0 0 ^ k) =
      (∑ z ∈ zeros T, (multiplicity z : ℂ) * deriv riemannZeta z ^ k) / (scale T : ℂ) ^ k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hd z hz, div_pow, mul_div_assoc]
  rw [hsum]
  unfold zeros
  ring

private theorem quotient_boundary (T : ℝ) (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    w ^ k * quotient T k w = shifted T k w := by
  classical
  unfold shifted quotient
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun a : ℂ => a / (totalMultiplicity T : ℂ))
  apply Finset.sum_congr rfl
  intro z hz
  have h : z ∈ criticalZeros T := mem_zeros hz
  rw [dslope_of_ne _ hw, slope_def_module]
  simp only [sub_zero, zero_div, add_zero, h.1, smul_eq_mul, mul_pow, inv_pow]
  field_simp [hw]

private theorem norm_average (f : ℂ → ℂ) :
    ‖Real.circleAverage f 0 1‖ ≤ Real.circleAverage (fun w => ‖f w‖) 0 1 := by
  unfold Real.circleAverage
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.norm_integral_le_integral_norm
  positivity

/-- A first absolute moment on the boundary controls variation at the centre.
This estimate uses the Cauchy kernel; it does not require a supremum bound. -/
private lemma variation {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2)) {w : ℂ}
    (hw : ‖w‖ < 1 / 2) :
    ‖f w - f 0‖ ≤ 2 * ‖w‖ * Real.circleAverage (fun u => ‖f u‖) 0 1 := by
  let ker (u : ℂ) := (u - 0) / (u-w)
  let g (u : ℂ) := ker u • f u
  have hd : DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) :=
    hf.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  have hmem : w ∈ ball (0:ℂ) |(1:ℝ)| := by
    rw [mem_ball, dist_zero_right, abs_one]; linarith
  have hn {u : ℂ} (hu : u ∈ sphere (0:ℂ) |(1:ℝ)|) : ‖u‖ = 1 := by
    simpa [mem_sphere] using hu
  have hl {u : ℂ} (hu : u ∈ sphere (0:ℂ) |(1:ℝ)|) : 1/2 < ‖u-w‖ := by
    linarith [norm_sub_norm_le u w, hn hu]
  have hne (u : ℂ) (hu : u ∈ sphere (0:ℂ) |(1:ℝ)|) : u-w ≠ 0 :=
    norm_pos_iff.mp (by linarith [hl hu])
  have hc : ContinuousOn f (sphere (0:ℂ) |(1:ℝ)|) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  have hk : ContinuousOn ker (sphere (0:ℂ) |(1:ℝ)|) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne
  have hg : ContinuousOn g (sphere (0:ℂ) |(1:ℝ)|) := hk.smul hc
  have hgw : Real.circleAverage g 0 1 = f w := hd.circleAverage_smul_div hmem
  rw [← hgw, ← hd.circleAverage, ← Real.circleAverage_fun_sub hg.circleIntegrable' hc.circleIntegrable']
  apply (norm_average _).trans
  rw [← smul_eq_mul (a := 2 * ‖w‖), ← Real.circleAverage_fun_smul]
  apply Real.circleAverage_mono (hg.sub hc).norm.circleIntegrable'
    ((continuousOn_const (c := 2 * ‖w‖)).mul hc.norm).circleIntegrable'
  intro u hu
  change ‖ker u * f u - f u‖ ≤ (2 * ‖w‖) * ‖f u‖
  have heq : ker u * f u - f u = w / (u-w) * f u := by
    dsimp [ker]; field_simp [hne u hu]; ring
  rw [heq, norm_mul, norm_div]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ (by linarith [hl hu] : 0 < ‖u-w‖)).2
  nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ ‖u-w‖ - 1/2 by linarith [hl hu])]

private theorem sparse_limit (n : ℕ) (h : sampledShiftEstimate n) :
    Tendsto (fun T => quotient T (n+1) 0) atTop (𝓝 (1 / ((n+2).factorial : ℂ))) := by
  rcases h with ⟨⟨C, hC, hbound⟩, s, a, hsne, hs, ha, hpoint⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  have hsn : Tendsto (fun j => ‖s j‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hs
  have hj : ∀ᶠ j : ℕ in atTop, 2 * ‖s j‖ * C < ε/3 := by
    have ht := (hsn.const_mul 2).mul_const C
    apply ht.eventually_lt_const
    simpa using he
  have hsmall : ∀ᶠ j in atTop, ‖s j‖ < 1/2 := hsn.eventually_lt_const (by norm_num)
  obtain ⟨j, hpj, hsj, haj⟩ := (hj.and (hsmall.and (Metric.tendsto_nhds.mp ha (ε/3) he))).exists
  have hp := hsne j
  filter_upwards [hbound, avoidsPole, Metric.tendsto_nhds.mp (hpoint j) (ε/3) he] with T hBT hPT hTj
  have hvar := variation (quotient_diff hPT (n+1)) (w := (s j)) hsj
  have hc : Real.circleAverage (fun u => ‖quotient T (n+1) u‖) 0 1 =
      Real.circleAverage (fun u => ‖shifted T (n+1) u‖) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    have hne : u ≠ 0 := by intro e; simp [e] at hu'
    change ‖quotient T (n+1) u‖ = ‖shifted T (n+1) u‖
    rw [← quotient_boundary T (n+1) hne, norm_mul, norm_pow, hu', one_pow, one_mul]
  rw [hc] at hvar
  have hv : dist (quotient T (n+1) 0) (quotient T (n+1) (s j)) < ε/3 := by
    rw [dist_comm, dist_eq_norm]
    exact (hvar.trans (mul_le_mul_of_nonneg_left hBT (mul_nonneg (by norm_num) (norm_nonneg _)))).trans_lt hpj
  have hq : shifted T (n+1) (s j) / (s j) ^ (n+1) =
      quotient T (n+1) (s j) := by
    rw [← quotient_boundary T (n+1) hp]; field_simp
  rw [hq] at hTj
  have ht := dist_triangle (quotient T (n+1) 0) (quotient T (n+1) (s j)) (a j)
  have hu := dist_triangle (quotient T (n+1) 0) (a j) (1 / ((n+2).factorial : ℂ))
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_07788.main := by
  intro h1 h2 rh k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨hprof, hzero⟩ := h2 n
  let err (T : ℝ) (w : ℂ) := quotient T (n+1) w - profile n w
  have hq : Tendsto (fun T => quotient T (n+1) 0) atTop (𝓝 (profile n 0)) := by
    obtain hb | hr := h1 rh n
    ·
      have hav : ∀ᶠ T : ℝ in atTop, ‖err T 0‖ ≤ Real.circleAverage
          (fun w => ‖shifted T (n+1) w - expected n w‖) 0 1 := by
        filter_upwards [avoidsPole] with T hpole
        have hdiff : DifferentiableOn ℂ (err T) (ball 0 2) := (quotient_diff hpole _).sub hprof
        have hd : DiffContOnCl ℂ (err T) (ball 0 |(1:ℝ)|) :=
          hdiff.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
        rw [← hd.circleAverage]
        apply (norm_average _).trans_eq
        apply Real.circleAverage_congr_sphere
        intro w hw
        have hn : ‖w‖ = 1 := by simpa [mem_sphere] using hw
        have hw' : w ≠ 0 := by intro e; simp [e] at hn
        change ‖quotient T (n+1) w - profile n w‖ = ‖shifted T (n+1) w - expected n w‖
        rw [expected_eq hw', ← quotient_boundary T (n+1) hw', ← mul_sub, norm_mul, norm_pow, hn, one_pow, one_mul]
      have he : Tendsto (fun T => err T 0) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hav hb
      simpa [err] using he.add (tendsto_const_nhds (x := profile n 0))
    · rw [hzero]; exact sparse_limit n hr
  have h := hq.mul_const (((n+2).factorial : ℕ) : ℂ)
  rw [hzero, div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero (n+2))] at h
  convert h using 1
  funext T
  rw [quotient_zero]
  simp [predicted, scale, div_eq_mul_inv, mul_assoc, mul_comm]

end OMA.R_arxiv_2509_07788_R1
