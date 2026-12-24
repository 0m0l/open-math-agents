import OMAStatements.S_mo_61072

open OMA.S_mo_61072
open Complex Filter Set Metric
open scoped Topology

private noncomputable def circ (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)
private noncomputable def g (t : ℝ) : ℂ := 1 - circ t
private noncomputable def d (t : ℝ) : ℂ := -(circ t * I)
private noncomputable def p (k : ℕ) : ℂ := (k : ℂ) + 1 / 2
private noncomputable def f (k : ℕ) (t : ℝ) : ℂ := g t ^ p k

private lemma ppos (k : ℕ) : 0 < (p k).re := by
  simp [p]
  positivity

private lemma pne (k : ℕ) : p k ≠ 0 := by
  intro h
  have := ppos k
  rw [h, zero_re] at this
  exact (lt_irrefl _ this)

private lemma slit {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : 1 - z ≠ 0) :
    1 - z ∈ slitPlane := by
  change 0 < (1-z).re ∨ (1-z).im ≠ 0
  by_cases hi : z.im = 0
  · left
    have hr := re_le_norm z
    have hne : z.re ≠ 1 := by
      intro h
      apply hn
      rw [sub_eq_zero]
      apply Complex.ext <;> simp [h, hi]
    simp only [sub_re, one_re]
    linarith [lt_of_le_of_ne (hr.trans hz) hne]
  · right
    simpa using hi

private lemma cnorm (t : ℝ) : ‖circ t‖ = 1 := norm_exp_ofReal_mul_I t

private lemma gder (t : ℝ) : HasDerivAt g (d t) t := by
  have h : HasDerivAt (fun x : ℂ => 1 - Complex.exp (x * I))
      (-(Complex.exp ((t : ℂ) * I) * I)) (t : ℂ) := by
    simpa [Function.comp_def] using (hasDerivAt_const (t : ℂ) (1 : ℂ)).fun_sub
      ((Complex.hasDerivAt_exp ((t : ℂ) * I)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const I))
  exact h.comp_ofReal

private lemma dn (t : ℝ) : d t ≠ 0 := by
  simp [d, circ, Complex.exp_ne_zero, Complex.I_ne_zero]

private lemma fc (k : ℕ) : Continuous (f k) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.continuousAt_cpow_const_of_re_pos _ (ppos k)).comp (gder t).continuousAt
  left
  change 0 ≤ 1 - (circ t).re
  linarith [re_le_norm (circ t), cnorm t]

private lemma fzero (k : ℕ) {t : ℝ} (ht : g t = 0) : f k t = 0 := by
  simp [f, ht, Complex.zero_cpow (pne k)]

private lemma fmul (k : ℕ) (t : ℝ) : f (k+1) t = f k t * g t := by
  by_cases ht : g t = 0
  · simp [fzero _ ht, ht]
  unfold f
  rw [show p (k+1) = p k + 1 by simp [p, Nat.cast_add]; ring,
    Complex.cpow_add _ _ ht, Complex.cpow_one]

private lemma fder (k : ℕ) (t : ℝ) :
    HasDerivAt (f (k+1)) (p (k+1) * f k t * d t) t := by
  by_cases ht : g t = 0
  · rw [fzero k ht, mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope]
    have h := ((fc k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (gder t).tendsto_slope
    rw [fzero k ht, zero_mul] at h
    apply h.congr'
    filter_upwards [] with y
    simp only [slope_def_module, fzero (k+1) ht, sub_zero, ht, fmul, smul_mul_assoc, mul_smul_comm]
  · have hs : g t ∈ slitPlane := slit (cnorm t).le ht
    have h := (Complex.hasStrictDerivAt_cpow_const (c := p (k+1)) hs).hasDerivAt.comp t (gder t)
    have hp : p (k+1) - 1 = p k := by simp [p, Nat.cast_add]; ring
    change HasDerivAt (fun x => g x ^ p (k+1)) (p (k+1) * g t ^ p k * d t) t
    rw [hp] at h
    exact h

private lemma cc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) circ := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => (t : ℂ)) := ofRealCLM.contDiff
  exact (h.mul contDiff_const).cexp

private lemma dc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d := by
  exact (cc.mul contDiff_const).neg

private lemma fcd (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (f k) := by
  induction k with
  | zero => simpa using (contDiff_zero (𝕜 := ℝ)).mpr (fc 0)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (fder k t).differentiableAt, by simp, ?_⟩
    have he : deriv (f (k+1)) = fun t => p (k+1) * f k t * d t :=
      funext fun t => (fder k t).deriv
    rw [he]
    have hh : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    exact (contDiff_const.mul ih).mul (dc.of_le hh)

private lemma fnonsmooth (k : ℕ) :
    ¬ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f k) := by
  induction k with
  | zero =>
    intro h
    have hg : (fun t => f 0 t * f 0 t) = g := by
      funext t
      by_cases ht : g t = 0
      · simp [fzero _ ht, ht]
      unfold f
      rw [← Complex.cpow_add _ _ ht, show p 0 + p 0 = 1 by norm_num [p],
        Complex.cpow_one]
    have hz : g 0 = 0 := by simp [g, circ]
    have hd := (h.differentiable (by simp) 0).hasDerivAt
    have he := hd.fun_mul hd
    rw [hg, fzero 0 hz, zero_mul, mul_zero, add_zero] at he
    exact dn 0 ((gder 0).unique he)
  | succ k ih =>
    intro h
    apply ih
    have hc := (contDiff_infty_iff_deriv.mp h).2
    have he : (fun t => deriv (f (k+1)) t / (p (k+1) * d t)) = f k := by
      funext t
      rw [(fder k t).deriv]
      field_simp [pne, dn]
      <;> ring
    rw [← he]
    have hden : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => p (k+1) * d t) :=
      contDiff_const.mul dc
    simpa only [div_eq_mul_inv, Pi.inv_apply] using hc.mul (hden.inv (fun t => mul_ne_zero (pne _) (dn t)))

theorem OMA.solution : type_of% @OMA.S_mo_61072.main := by
  intro r hr
  refine ⟨f r, ?_, fcd r, ?_, ?_⟩
  · intro t
    have he : circ (t + 2 * Real.pi) = circ t := by
      unfold circ
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp [f, g, he]
  · refine ⟨fun z => (1-z) ^ p r, ?_, ?_, fun t => rfl⟩
    · intro z hz
      have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
      have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
      have hs : 1-z ∈ slitPlane := by
        left
        simp only [sub_re, one_re]
        linarith [re_le_norm z]
      have hb := ((ha.clog hs).mul (analyticAt_const (v := p r))).cexp
      apply AnalyticAt.harmonicAt
      apply hb.congr
      filter_upwards [ha.continuousAt.eventually (isOpen_slitPlane.mem_nhds hs)] with w hw
      exact (Complex.cpow_def_of_ne_zero (slitPlane_ne_zero hw) _).symm
    · intro z hz
      have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      apply ContinuousAt.continuousWithinAt
      apply (Complex.continuousAt_cpow_const_of_re_pos _ (ppos r)).comp
      · fun_prop
      · left
        simp only [sub_re, one_re]
        linarith [re_le_norm z]
  · intro H hh hc hb
    rintro ⟨U, ext, ho, hu, hs, he⟩
    apply fnonsmooth r
    have hmem (t : ℝ) : circ t ∈ closedBall (0 : ℂ) 1 := by
      simp [mem_closedBall, dist_zero_right, cnorm]
    have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ext (circ t)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro t
      exact (hs.contDiffAt (ho.mem_nhds (hu (hmem t)))).comp t cc.contDiffAt
    have heq : (fun t => ext (circ t)) = f r := funext fun t =>
      (he (hmem t)).trans (hb t)
    rwa [heq] at hcomp
