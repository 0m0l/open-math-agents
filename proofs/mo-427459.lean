import OMAStatements.S_mo_427459

open OMA.S_mo_427459
open MeasureTheory Filter Topology
open scoped ContDiff

namespace mo427459

/-! ## Basic facts about the disk -/

noncomputable def nsq (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

theorem nsq_eq (z : ℂ) : nsq z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, nsq]

theorem nsq_nonneg (z : ℂ) : 0 ≤ nsq z := by
  unfold nsq
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

theorem nsq_contDiff : ContDiff ℝ 1 nsq := by
  show ContDiff ℝ 1 (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem nsq_continuous : Continuous nsq := nsq_contDiff.continuous

theorem D_open : IsOpen D := Metric.isOpen_ball

theorem mem_D_iff (z : ℂ) : z ∈ D ↔ nsq z < 1 := by
  rw [nsq_eq, D, Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

theorem D_or {ρ : ℝ} (hρ : ρ < 1) (z : ℂ) : z ∈ D ∨ ρ < nsq z := by
  by_cases h : z ∈ D
  · exact Or.inl h
  · right
    rw [mem_D_iff] at h
    push Not at h
    linarith

theorem glue_contDiff {F : ℂ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (h1 : ∀ z ∈ D, ContDiffAt ℝ 1 F z)
    (h2 : ∀ z, ρ < nsq z → F =ᶠ[𝓝 z] fun _ => (0 : ℝ)) : ContDiff ℝ 1 F := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases D_or hρ z with h | h
  · exact h1 z h
  · exact contDiffAt_const.congr_of_eventuallyEq (h2 z h)

theorem glue_cont {F : ℂ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (h1 : ContinuousOn F D)
    (h2 : ∀ z, ρ < nsq z → F =ᶠ[𝓝 z] fun _ => (0 : ℝ)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases D_or hρ z with h | h
  · exact h1.continuousAt (D_open.mem_nhds h)
  · exact continuousAt_const.congr (h2 z h).symm

theorem glue_supp {F : ℂ → ℝ} {ρ : ℝ} (hρ : ρ < 1) (h2 : ∀ z, ρ < nsq z → F z = 0) :
    HasCompactSupport F := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
  intro z hz
  apply h2
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have : 1 < nsq z := by
    rw [nsq_eq]
    nlinarith [norm_nonneg z]
  linarith

/-! ## Directional derivatives and the Laplacian -/

noncomputable def pd (g : ℂ → ℝ) (v : ℂ) (w : ℂ) : ℝ := fderiv ℝ g w v

theorem lap_eq (g : ℂ → ℝ) (z : ℂ) (hg : ContDiffAt ℝ 2 g z) :
    Laplacian.laplacian g z =
      fderiv ℝ (pd g 1) z 1 + fderiv ℝ (pd g Complex.I) z Complex.I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ v : ℂ, fderiv ℝ (pd g v) z v = fderiv ℝ (fderiv ℝ g) z v v := by
    intro v
    have h1 : pd g v = fun w => (fderiv ℝ g w) ((fun _ : ℂ => v) w) := rfl
    rw [h1, fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [key, key, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem pd_comp (P : ℂ → ℝ) (φ : ℝ → ℝ) (v w : ℂ) (hP : DifferentiableAt ℝ P w)
    (hφ : DifferentiableAt ℝ φ (P w)) : pd (φ ∘ P) v w = deriv φ (P w) * pd P v w := by
  unfold pd
  rw [(hφ.hasDerivAt.comp_hasFDerivAt w hP.hasFDerivAt).fderiv]
  simp

theorem lap_comp (P : ℂ → ℝ) (φ : ℝ → ℝ) (z : ℂ) (hP : ContDiffAt ℝ 2 P z)
    (hφ : ContDiffAt ℝ 2 φ (P z)) (hφ' : DifferentiableAt ℝ (deriv φ) (P z)) :
    Laplacian.laplacian (φ ∘ P) z =
      deriv (deriv φ) (P z) * (pd P 1 z ^ 2 + pd P Complex.I z ^ 2) +
        deriv φ (P z) * Laplacian.laplacian P z := by
  have hcomp : ContDiffAt ℝ 2 (φ ∘ P) z := hφ.comp z hP
  have hP1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ P w :=
    (hP.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hφ1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ (P w) :=
    hP.continuousAt.tendsto.eventually
      ((hφ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have hPd : ∀ v : ℂ, DifferentiableAt ℝ (pd P v) z := by
    intro v
    have hd : DifferentiableAt ℝ (fderiv ℝ P) z :=
      (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.clm_apply (differentiableAt_const v)
  have key : ∀ v : ℂ, fderiv ℝ (pd (φ ∘ P) v) z v =
      deriv (deriv φ) (P z) * pd P v z ^ 2 + deriv φ (P z) * fderiv ℝ (pd P v) z v := by
    intro v
    have hev : pd (φ ∘ P) v =ᶠ[𝓝 z] fun w => deriv φ (P w) * pd P v w := by
      filter_upwards [hP1, hφ1] with w hw1 hw2
      exact pd_comp P φ v w hw1 hw2
    rw [hev.fderiv_eq]
    have hd1 : HasFDerivAt (fun w => deriv φ (P w)) (deriv (deriv φ) (P z) • fderiv ℝ P z) z :=
      hφ'.hasDerivAt.comp_hasFDerivAt z hP1.self_of_nhds.hasFDerivAt
    have hd2 := (hPd v).hasFDerivAt
    have hd3 : HasFDerivAt (fun w => deriv φ (P w) * pd P v w) _ z := hd1.mul hd2
    rw [hd3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    unfold pd
    ring
  rw [lap_eq _ z hcomp, lap_eq _ z hP, key, key]
  ring

/-! ## The eigenfunction `P^s` -/

noncomputable def Fm (z : ℂ) : ℂ := (1 + z) / (1 - z)

noncomputable def Pk (z : ℂ) : ℝ := (Fm z).re

theorem one_sub_ne (z : ℂ) (hz : z ∈ D) : 1 - z ≠ 0 := by
  intro h
  have h1 : z = 1 := by linear_combination -h
  rw [h1, mem_D_iff, nsq] at hz
  simp at hz

theorem Pk_eq (z : ℂ) :
    Pk z = (1 - (z.re ^ 2 + z.im ^ 2)) / ((1 - z.re) ^ 2 + z.im ^ 2) := by
  simp only [Pk, Fm, Complex.div_re, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
  ring

theorem denom_pos (z : ℂ) (hz : z ∈ D) : 0 < (1 - z.re) ^ 2 + z.im ^ 2 := by
  rw [mem_D_iff, nsq] at hz
  have : z.re < 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have : 0 < (1 - z.re) ^ 2 := by
    have : 0 < 1 - z.re := by linarith
    positivity
  positivity

theorem Pk_pos (z : ℂ) (hz : z ∈ D) : 0 < Pk z := by
  rw [Pk_eq]
  have h1 := denom_pos z hz
  rw [mem_D_iff, nsq] at hz
  apply div_pos _ h1
  nlinarith

theorem Fm_hasDerivAt (z : ℂ) (hz : z ∈ D) : HasDerivAt Fm (2 / (1 - z) ^ 2) z := by
  have hne := one_sub_ne z hz
  have h := ((hasDerivAt_id' z).const_add 1).div ((hasDerivAt_id' z).const_sub 1) hne
  have e : ((1 : ℂ) * (1 - z) - (1 + z) * -1) / (1 - z) ^ 2 = 2 / (1 - z) ^ 2 := by ring
  rw [e] at h
  exact h

theorem Fm_analyticAt (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ Fm z := by
  have hd : DifferentiableOn ℂ Fm D := fun w hw =>
    (Fm_hasDerivAt w hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (D_open.mem_nhds hz)

theorem Pk_harm (z : ℂ) (hz : z ∈ D) : InnerProductSpace.HarmonicAt Pk z :=
  (Fm_analyticAt z hz).harmonicAt_re

theorem Pk_smooth (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ Pk z := by
  have h1 : ContDiffAt ℂ ∞ Fm z := (Fm_analyticAt z hz).contDiffAt
  have h2 : ContDiffAt ℝ ∞ Fm z := h1.restrict_scalars ℝ
  have h3 := Complex.reCLM.contDiff.contDiffAt.comp z h2
  convert h3 using 1
  funext w
  simp [Pk]

theorem Pk_pd (z : ℂ) (hz : z ∈ D) (v : ℂ) : pd Pk v z = ((2 / (1 - z) ^ 2) * v).re := by
  have h : HasFDerivAt Pk (Complex.reCLM.comp ((2 / (1 - z) ^ 2) • (1 : ℂ →L[ℝ] ℂ))) z :=
    Complex.reCLM.hasFDerivAt.comp z (Fm_hasDerivAt z hz).complexToReal_fderiv
  unfold pd
  rw [h.fderiv]
  simp

theorem Pk_grad (z : ℂ) (hz : z ∈ D) :
    pd Pk 1 z ^ 2 + pd Pk Complex.I z ^ 2 = 4 * Pk z ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
  rw [Pk_pd z hz, Pk_pd z hz]
  have hc : ((2 / (1 - z) ^ 2) * 1).re ^ 2 + ((2 / (1 - z) ^ 2) * Complex.I).re ^ 2 =
      Complex.normSq (2 / (1 - z) ^ 2) := by
    rw [mul_one, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.normSq_apply]
    ring
  have hn : Complex.normSq (1 - z) = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h3 : Complex.normSq (2 : ℂ) = 4 := by
    rw [Complex.normSq_apply]
    norm_num
  have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hc, Complex.normSq_div, map_pow, hn, h3, Pk_eq, hz2]
  have h1 := denom_pos z hz
  have h2 : 0 < 1 - (z.re ^ 2 + z.im ^ 2) := by
    rw [mem_D_iff, nsq] at hz
    nlinarith
  rw [div_pow]
  field_simp

theorem h_lap (s : ℝ) (z : ℂ) (hz : z ∈ D) :
    hypLap (fun w => Pk w ^ s) z = s * (s - 1) * Pk z ^ s := by
  have hP := Pk_pos z hz
  have hharm := Pk_harm z hz
  have hlapP : Laplacian.laplacian Pk z = 0 := by
    have := hharm.2.eq_of_nhds
    simpa using this
  have hφ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ s) (Pk z) :=
    Real.contDiffAt_rpow_const_of_ne hP.ne'
  have hdφ : deriv (fun t : ℝ => t ^ s) = fun t => s * t ^ (s - 1) :=
    Real.deriv_rpow_const' s
  have hφd : HasDerivAt (fun t : ℝ => s * t ^ (s - 1)) (s * ((s - 1) * Pk z ^ (s - 1 - 1)))
      (Pk z) := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hP.ne')).const_mul s
  have hφ' : DifferentiableAt ℝ (deriv (fun t : ℝ => t ^ s)) (Pk z) := by
    rw [hdφ]
    exact hφd.differentiableAt
  have hdd : deriv (deriv (fun t : ℝ => t ^ s)) (Pk z) = s * ((s - 1) * Pk z ^ (s - 1 - 1)) := by
    rw [hdφ]
    exact hφd.deriv
  have hcomp := lap_comp Pk (fun t : ℝ => t ^ s) z hharm.1 hφ hφ'
  have e1 : (fun w => Pk w ^ s) = (fun t : ℝ => t ^ s) ∘ Pk := rfl
  have hr : 0 < 1 - ‖z‖ ^ 2 := by
    have := (mem_D_iff z).mp hz
    rw [nsq_eq] at this
    linarith
  have e2 : Pk z ^ (s - 1 - 1) = Pk z ^ s / Pk z ^ 2 := by
    rw [show s - 1 - 1 = s - 2 by ring, Real.rpow_sub hP, Real.rpow_two]
  unfold hypLap
  rw [e1, hcomp, hdd, hlapP, Pk_grad z hz, e2]
  field_simp
  ring

/-! ## Cutoff functions -/

noncomputable def eta (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem eta_contDiff : ContDiff ℝ 1 eta := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact h.comp (contDiff_const.sub contDiff_id)

theorem eta_eq_zero {s : ℝ} (hs : 2 ≤ s) : eta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eta_eq_one {s : ℝ} (hs : s ≤ 1) : eta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_nonneg (s : ℝ) : 0 ≤ eta s := Real.smoothTransition.nonneg _

theorem eta_anti {a b : ℝ} (h : a ≤ b) : eta b ≤ eta a :=
  Real.smoothTransition.monotone (by linarith)

theorem eta_deriv_bound : ∃ C, ∀ s, |deriv eta s| ≤ C := by
  have hc : Continuous (deriv eta) := eta_contDiff.continuous_deriv le_rfl
  have hz : ∀ s, s ∉ Set.Icc (1 : ℝ) 2 → deriv eta s = 0 := by
    intro s hs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have hev : eta =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show s < 1 from hs)] with u hu
        exact eta_eq_one (le_of_lt hu)
      rw [hev.deriv_eq]
      simp
    · have hev : eta =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show 2 < s from hs)] with u hu
        exact eta_eq_zero (le_of_lt hu)
      rw [hev.deriv_eq]
      simp
  have hs : HasCompactSupport (deriv eta) := HasCompactSupport.intro isCompact_Icc hz
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun s => by simpa [Real.norm_eq_abs] using hC s⟩

noncomputable def theta (n t : ℝ) : ℝ := if t < 1 then eta (-Real.log (1 - t) / n) else 0

theorem theta_zero {n t : ℝ} (hn : 0 < n) (ht : 1 - Real.exp (-2 * n) < t) : theta n t = 0 := by
  unfold theta
  split_ifs with h1
  · apply eta_eq_zero
    have h2 : 0 < 1 - t := by linarith
    have h3 : 1 - t < Real.exp (-2 * n) := by linarith
    have h4 : Real.log (1 - t) < -2 * n := (Real.log_lt_iff_lt_exp h2).mpr h3
    rw [le_div_iff₀ hn]
    linarith
  · rfl

theorem theta_eq {n t : ℝ} (ht : t < 1) :
    theta n =ᶠ[𝓝 t] fun u => eta (-Real.log (1 - u) / n) := by
  filter_upwards [Iio_mem_nhds ht] with u hu
  simp [theta, Set.mem_Iio.mp hu]

theorem theta_contDiff {n : ℝ} (hn : 0 < n) : ContDiff ℝ 1 (theta n) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 1
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (theta_eq ht)
    have h1 : ContDiffAt ℝ 1 (fun u : ℝ => -Real.log (1 - u) / n) t :=
      ((contDiffAt_const.sub contDiffAt_id).log (by simp; linarith)).neg.div_const n
    exact eta_contDiff.contDiffAt.comp t h1
  · have hlt : 1 - Real.exp (-2 * n) < t := by
      have := Real.exp_pos (-2 * n)
      push Not at ht
      linarith
    have hev : theta n =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hlt] with u hu
      exact theta_zero hn hu
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem theta_hasDerivAt {n t : ℝ} (ht : t < 1) :
    HasDerivAt (theta n) (deriv eta (-Real.log (1 - t) / n) * (1 / (1 - t) / n)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t :=
    h1.log (sub_ne_zero.mpr ht.ne')
  have h3 : HasDerivAt (fun u : ℝ => -Real.log (1 - u) / n) (-(-1 / (1 - t)) / n) t :=
    h2.neg.div_const n
  have h4 := ((eta_contDiff.differentiable (by norm_num)) (-Real.log (1 - t) / n)).hasDerivAt.comp
    t h3
  have e : -(-1 / (1 - t)) / n = 1 / (1 - t) / n := by ring
  rw [e] at h4
  exact h4.congr_of_eventuallyEq (theta_eq ht)

noncomputable def cut (n : ℝ) (z : ℂ) : ℝ := theta n (nsq z)

theorem nsq_hasFDerivAt (z : ℂ) :
    HasFDerivAt nsq ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
      (z.im • Complex.imCLM + z.im • Complex.imCLM)) z := by
  have h1 := (Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))
  have h2 := (Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z))
  exact h1.add h2

theorem nsq_pd (z v : ℂ) : pd nsq v z = 2 * z.re * v.re + 2 * z.im * v.im := by
  unfold pd
  rw [(nsq_hasFDerivAt z).fderiv]
  simp
  ring

theorem cut_contDiff {n : ℝ} (hn : 0 < n) : ContDiff ℝ 1 (cut n) :=
  (theta_contDiff hn).comp nsq_contDiff

theorem cut_zero {n : ℝ} (hn : 0 < n) (z : ℂ) (hz : 1 - Real.exp (-2 * n) < nsq z) :
    cut n z = 0 := theta_zero hn hz

theorem cut_nonneg (n : ℝ) (z : ℂ) : 0 ≤ cut n z := by
  unfold cut theta
  split_ifs
  · exact eta_nonneg _
  · exact le_rfl

theorem cut_mono {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) (z : ℂ) : cut m z ≤ cut n z := by
  unfold cut theta
  split_ifs with h
  · apply eta_anti
    have h0 := nsq_nonneg z
    have hL : 0 ≤ -Real.log (1 - nsq z) := by
      have : Real.log (1 - nsq z) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    exact div_le_div_of_nonneg_left hL hm hmn
  · exact le_rfl

theorem cut_one {n : ℝ} (hn : 0 < n) (z : ℂ) (hz : nsq z < 1)
    (hL : -Real.log (1 - nsq z) ≤ n) : cut n z = 1 := by
  unfold cut theta
  rw [if_pos hz]
  apply eta_eq_one
  rw [div_le_one hn]
  exact hL

theorem cut_loc {n : ℝ} (hn : 0 < n) (z : ℂ) (hz : 1 - Real.exp (-2 * n) < nsq z) :
    cut n =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  have hopen : IsOpen {w : ℂ | 1 - Real.exp (-2 * n) < nsq w} :=
    isOpen_lt continuous_const nsq_continuous
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact cut_zero hn w hw

theorem cut_pd_zero {n : ℝ} (hn : 0 < n) (v w : ℂ) (hw : 1 - Real.exp (-2 * n) < nsq w) :
    pd (cut n) v w = 0 := by
  unfold pd
  rw [(cut_loc hn w hw).fderiv_eq]
  simp

theorem cut_grad {n : ℝ} (hn : 0 < n) {C : ℝ} (hC : ∀ s, |deriv eta s| ≤ C) (z : ℂ)
    (hz : nsq z < 1) :
    pd (cut n) 1 z ^ 2 + pd (cut n) Complex.I z ^ 2 ≤ (C / n) ^ 2 * (4 / (1 - nsq z) ^ 2) := by
  have hth := theta_hasDerivAt (n := n) hz
  have e : ∀ v, pd (cut n) v z =
      deriv eta (-Real.log (1 - nsq z) / n) * (1 / (1 - nsq z) / n) * pd nsq v z := by
    intro v
    have := pd_comp nsq (theta n) v z (nsq_hasFDerivAt z).differentiableAt hth.differentiableAt
    rw [hth.deriv] at this
    exact this
  have h0 := nsq_nonneg z
  have h1 : 0 < 1 - nsq z := by linarith
  set d := deriv eta (-Real.log (1 - nsq z) / n) with hd
  have hdC : |d| ≤ C := hC _
  have hd2 : d ^ 2 ≤ C ^ 2 := by
    have := abs_le.mp hdC
    nlinarith
  have lhs : pd (cut n) 1 z ^ 2 + pd (cut n) Complex.I z ^ 2 =
      d ^ 2 * (4 * nsq z) / ((1 - nsq z) ^ 2 * n ^ 2) := by
    rw [e, e, nsq_pd, nsq_pd]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    unfold nsq
    field_simp
    ring
  rw [lhs, div_le_iff₀ (by positivity)]
  have : (C / n) ^ 2 * (4 / (1 - nsq z) ^ 2) * ((1 - nsq z) ^ 2 * n ^ 2) = 4 * C ^ 2 := by
    field_simp
  rw [this]
  nlinarith [sq_nonneg d]

/-! ## Integration by parts -/

theorem integral_fderiv_zero (W : ℂ → ℝ) (v : ℂ) (hW : ContDiff ℝ 1 W)
    (hs : HasCompactSupport W) : ∫ z, fderiv ℝ W z v = 0 := by
  have hdiff : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hc1 : Continuous (fun z => fderiv ℝ W z v) :=
    (hW.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi1 : Integrable (fun z => fderiv ℝ W z v) :=
    hc1.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have hi2 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hs
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := W) (v := v) (by simp) (by simpa using hi1)
    (by simpa using hi2) (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa using this

/-! ## The energy inequality -/

noncomputable def wt (z : ℂ) : ℝ := 4 / (1 - ‖z‖ ^ 2) ^ 2

theorem wt_nonneg (z : ℂ) : 0 ≤ wt z := by
  unfold wt
  positivity

theorem main_ineq (f : ℂ → ℝ) (μ : ℝ) (hf : ContDiffOn ℝ 2 f D)
    (hΔ : ∀ z ∈ D, hypLap f z = μ ^ 2 * f z) {C : ℝ} (hC : ∀ s, |deriv eta s| ≤ C)
    {n : ℝ} (hn : 0 < n) (hint : Integrable (D.indicator (fun z => f z ^ 2 * wt z))) :
    ∫ z, cut n z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) ≤
      4 * (C / n) ^ 2 * ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z := by
  set ρ := 1 - Real.exp (-2 * n) with hρdef
  have hρ : ρ < 1 := by
    have := Real.exp_pos (-2 * n)
    linarith
  have hfD : ∀ z ∈ D, ContDiffAt ℝ 2 f z := fun z hz => hf.contDiffAt (D_open.mem_nhds hz)
  have hcut : ContDiff ℝ 1 (cut n) := cut_contDiff hn
  have hpdc : ∀ v, Continuous (pd (cut n) v) := fun v =>
    (hcut.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpdf : ∀ v, ∀ z ∈ D, ContDiffAt ℝ 1 (pd f v) z := fun v z hz =>
    ((hfD z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hpdfc : ∀ v, ContinuousOn (pd f v) D := fun v z hz =>
    (hpdf v z hz).continuousAt.continuousWithinAt
  have hopen : IsOpen {w : ℂ | ρ < nsq w} := isOpen_lt continuous_const nsq_continuous
  -- the vector field components
  set W : ℂ → ℂ → ℝ := fun v z => cut n z * cut n z * f z * pd f v z with hWdef
  have hWloc : ∀ v z, ρ < nsq z → W v =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    intro v z hz
    filter_upwards [cut_loc hn z hz] with w hw
    simp [hWdef, hw]
  have hWcd : ∀ v, ContDiff ℝ 1 (W v) := by
    intro v
    apply glue_contDiff hρ _ (hWloc v)
    intro z hz
    exact ((hcut.contDiffAt.mul hcut.contDiffAt).mul ((hfD z hz).of_le (by norm_num))).mul
      (hpdf v z hz)
  have hWsupp : ∀ v, HasCompactSupport (W v) := fun v =>
    glue_supp hρ (fun z hz => by simp [hWdef, cut_zero hn z hz])
  have hWint : ∀ v, ∫ z, fderiv ℝ (W v) z v = 0 := fun v =>
    integral_fderiv_zero (W v) v (hWcd v) (hWsupp v)
  have hWd : ∀ v, ∀ z ∈ D, fderiv ℝ (W v) z v =
      2 * cut n z * pd (cut n) v z * f z * pd f v z + cut n z ^ 2 * pd f v z ^ 2 +
        cut n z ^ 2 * f z * fderiv ℝ (pd f v) z v := by
    intro v z hz
    have h1 : HasFDerivAt (cut n) (fderiv ℝ (cut n) z) z :=
      (hcut.differentiable (by norm_num) z).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hfD z hz).differentiableAt (by norm_num)).hasFDerivAt
    have h3 : HasFDerivAt (pd f v) (fderiv ℝ (pd f v) z) z :=
      ((hpdf v z hz).differentiableAt (by norm_num)).hasFDerivAt
    have h4 := ((h1.mul h1).mul h2).mul h3
    have h5 : HasFDerivAt (W v) _ z := h4
    rw [h5.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Pi.mul_apply]
    unfold pd
    ring
  set G : ℂ → ℝ := fun z => cut n z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) with hGdef
  set H : ℂ → ℝ := fun z => f z ^ 2 * (pd (cut n) 1 z ^ 2 + pd (cut n) Complex.I z ^ 2)
    with hHdef
  set Dv : ℂ → ℝ := fun z => fderiv ℝ (W 1) z 1 + fderiv ℝ (W Complex.I) z Complex.I
    with hDvdef
  have hpt : ∀ z, G z ≤ 2 * Dv z + 4 * H z := by
    intro z
    by_cases hzρ : ρ < nsq z
    · have e1 := (hWloc 1 z hzρ).fderiv_eq (𝕜 := ℝ)
      have e2 := (hWloc Complex.I z hzρ).fderiv_eq (𝕜 := ℝ)
      simp only [hGdef, hHdef, hDvdef, e1, e2, cut_zero hn z hzρ, cut_pd_zero hn _ z hzρ]
      simp
    · have hz : z ∈ D := by
        rw [mem_D_iff]
        push Not at hzρ
        linarith
      have hlap := lap_eq f z (hfD z hz)
      have hh := hΔ z hz
      unfold hypLap at hh
      have hr : 0 < 1 - ‖z‖ ^ 2 := by
        have := (mem_D_iff z).mp hz
        rw [nsq_eq] at this
        linarith
      have hΔ' : Laplacian.laplacian f z = μ ^ 2 * f z * (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
        field_simp
        linarith
      have hsum : fderiv ℝ (pd f 1) z 1 + fderiv ℝ (pd f Complex.I) z Complex.I =
          μ ^ 2 * f z * (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
        rw [← hlap, hΔ']
      have hT : 0 ≤ cut n z ^ 2 * f z *
          (fderiv ℝ (pd f 1) z 1 + fderiv ℝ (pd f Complex.I) z Complex.I) := by
        rw [hsum]
        have : cut n z ^ 2 * f z * (μ ^ 2 * f z * (4 / (1 - ‖z‖ ^ 2) ^ 2)) =
            (cut n z * f z * μ) ^ 2 * (4 / (1 - ‖z‖ ^ 2) ^ 2) := by ring
        rw [this]
        positivity
      simp only [hGdef, hHdef, hDvdef]
      rw [hWd 1 z hz, hWd Complex.I z hz]
      nlinarith [sq_nonneg (cut n z * pd f 1 z + 2 * f z * pd (cut n) 1 z),
        sq_nonneg (cut n z * pd f Complex.I z + 2 * f z * pd (cut n) Complex.I z), hT]
  have hGc : Continuous G := by
    apply glue_cont hρ
    · exact (hcut.continuous.continuousOn.pow 2).mul
        (((hpdfc 1).pow 2).add ((hpdfc Complex.I).pow 2))
    · intro z hz
      filter_upwards [cut_loc hn z hz] with w hw
      simp [hGdef, hw]
  have hGs : HasCompactSupport G := glue_supp hρ (fun z hz => by simp [hGdef, cut_zero hn z hz])
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
  have hHc : Continuous H := by
    apply glue_cont hρ
    · exact (hf.continuousOn.pow 2).mul
        (((hpdc 1).continuousOn.pow 2).add ((hpdc Complex.I).continuousOn.pow 2))
    · intro z hz
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [hHdef, cut_pd_zero hn _ w hw]
  have hHs : HasCompactSupport H :=
    glue_supp hρ (fun z hz => by simp [hHdef, cut_pd_zero hn _ z hz])
  have hHi : Integrable H := hHc.integrable_of_hasCompactSupport hHs
  have hDi : ∀ v, Integrable (fun z => fderiv ℝ (W v) z v) := fun v =>
    (((hWcd v).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hWsupp v).fderiv_apply ℝ v)
  have hDvi : Integrable Dv := (hDi 1).add (hDi Complex.I)
  have h1 : ∫ z, G z ≤ ∫ z, (2 * Dv z + 4 * H z) :=
    integral_mono hGi ((hDvi.const_mul 2).add (hHi.const_mul 4)) hpt
  have h2 : ∫ z, (2 * Dv z + 4 * H z) = 4 * ∫ z, H z := by
    rw [integral_add (hDvi.const_mul 2) (hHi.const_mul 4), integral_const_mul,
      integral_const_mul]
    have : ∫ z, Dv z = 0 := by
      rw [hDvdef, integral_add (hDi 1) (hDi Complex.I), hWint 1, hWint Complex.I]
      simp
    rw [this]
    ring
  have h3 : ∫ z, H z ≤ (C / n) ^ 2 * ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z := by
    rw [← integral_const_mul]
    apply integral_mono hHi (hint.const_mul _)
    intro z
    by_cases hzρ : ρ < nsq z
    · have h0 : 0 ≤ D.indicator (fun z => f z ^ 2 * wt z) z :=
        Set.indicator_nonneg (fun w _ => mul_nonneg (sq_nonneg _) (wt_nonneg w)) z
      simp only [hHdef, cut_pd_zero hn _ z hzρ]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      positivity
    · have hz : z ∈ D := by
        rw [mem_D_iff]
        push Not at hzρ
        linarith
      simp only [hHdef, Set.indicator_of_mem hz]
      have hg := cut_grad hn hC z ((mem_D_iff z).mp hz)
      have hw : 4 / (1 - nsq z) ^ 2 = wt z := by rw [wt, nsq_eq]
      rw [hw] at hg
      have hf2 : 0 ≤ f z ^ 2 := sq_nonneg _
      calc f z ^ 2 * (pd (cut n) 1 z ^ 2 + pd (cut n) Complex.I z ^ 2)
          ≤ f z ^ 2 * ((C / n) ^ 2 * wt z) := mul_le_mul_of_nonneg_left hg hf2
        _ = (C / n) ^ 2 * (f z ^ 2 * wt z) := by ring
  calc ∫ z, cut n z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) = ∫ z, G z := rfl
    _ ≤ ∫ z, (2 * Dv z + 4 * H z) := h1
    _ = 4 * ∫ z, H z := h2
    _ ≤ 4 * ((C / n) ^ 2 * ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) := by
        linarith
    _ = 4 * (C / n) ^ 2 * ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z := by ring

theorem G_props (f : ℂ → ℝ) (hf : ContDiffOn ℝ 2 f D) {m : ℝ} (hm : 0 < m) :
    Continuous (fun z => cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) ∧
    HasCompactSupport (fun z => cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) := by
  have hρ : 1 - Real.exp (-2 * m) < 1 := by
    have := Real.exp_pos (-2 * m)
    linarith
  have hfD : ∀ z ∈ D, ContDiffAt ℝ 2 f z := fun z hz => hf.contDiffAt (D_open.mem_nhds hz)
  have hpdfc : ∀ v, ContinuousOn (pd f v) D := fun v z hz =>
    (((hfD z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  constructor
  · apply glue_cont hρ
    · exact ((cut_contDiff hm).continuous.continuousOn.pow 2).mul
        (((hpdfc 1).pow 2).add ((hpdfc Complex.I).pow 2))
    · intro z hz
      filter_upwards [cut_loc hm z hz] with w hw
      simp [hw]
  · exact glue_supp hρ (fun z hz => by simp [cut_zero hm z hz])

theorem int_of_memLp (f : ℂ → ℝ) (hL : MemLp f 2 hypVol) :
    Integrable (D.indicator (fun z => f z ^ 2 * wt z)) := by
  have h1 := hL.integrable_sq
  unfold hypVol at h1
  have hmeas : Measurable (fun z : ℂ => ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) := by fun_prop
  rw [integrable_withDensity_iff hmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at h1
  rw [integrable_indicator_iff D_open.measurableSet]
  refine h1.congr (ae_of_all _ (fun z => ?_))
  simp only [wt]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem hypVol_univ : hypVol Set.univ = ⊤ := by
  rw [hypVol, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have hr0 : (0 : ℝ) ≤ r := r.2
  set δ : ℝ := 1 / ((r : ℝ) + 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith
  set ρ := Real.sqrt (1 - δ) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hρ1 : ρ < 1 := by nlinarith
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ D := Metric.closedBall_subset_ball hρ1
  have hvolD : volume D = ENNReal.ofReal Real.pi := by
    rw [D, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hvolB : volume (Metric.closedBall (0 : ℂ) ρ) = ENNReal.ofReal ((1 - δ) * Real.pi) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hρ0, hρ2, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by linarith)]
  have hvolA : volume (D \ Metric.closedBall (0 : ℂ) ρ) = ENNReal.ofReal (δ * Real.pi) := by
    rw [measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne, hvolD, hvolB, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  have hmeas : Measurable (fun z : ℂ => ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) := by fun_prop
  calc (r : ENNReal) ≤ ENNReal.ofReal (4 / δ ^ 2) * volume (D \ Metric.closedBall (0 : ℂ) ρ) := by
        rw [hvolA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have e : 4 / δ ^ 2 * (δ * Real.pi) = 4 * Real.pi * ((r : ℝ) + 2) := by
          rw [hδ]
          field_simp
        rw [e]
        nlinarith [Real.pi_gt_three]
    _ = ∫⁻ _ in D \ Metric.closedBall (0 : ℂ) ρ, ENNReal.ofReal (4 / δ ^ 2) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in D \ Metric.closedBall (0 : ℂ) ρ, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
        apply setLIntegral_mono hmeas
        intro z hz
        obtain ⟨hz1, hz2⟩ := hz
        rw [D, Metric.mem_ball, dist_zero_right] at hz1
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz2
        apply ENNReal.ofReal_le_ofReal
        have ha : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have hb : 1 - ‖z‖ ^ 2 < δ := by nlinarith
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
    _ ≤ ∫⁻ z in D, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := lintegral_mono_set Set.sdiff_subset

theorem part1 (μ : ℝ) (f : ℂ → ℝ) (hf : ContDiffOn ℝ 2 f D) (hL : MemLp f 2 hypVol)
    (hΔ : ∀ z ∈ D, hypLap f z = μ ^ 2 * f z) : ∀ z ∈ D, f z = 0 := by
  obtain ⟨C, hC⟩ := eta_deriv_bound
  have hint := int_of_memLp f hL
  have hK0 : 0 ≤ ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z := integral_nonneg (fun z =>
    Set.indicator_nonneg (fun w _ => mul_nonneg (sq_nonneg _) (wt_nonneg w)) z)
  have hGzero : ∀ m : ℝ, 0 < m →
      ∀ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) = 0 := by
    intro m hm
    obtain ⟨hGc, hGs⟩ := G_props f hf hm
    have hGnn : 0 ≤ fun z => cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) :=
      fun z => by positivity
    have hle : ∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hn1 : 1 ≤ max (max m 1) (4 * C ^ 2 * (∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) /
          (∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) + 1) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hnm : m ≤ max (max m 1) (4 * C ^ 2 * (∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) /
          (∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) + 1) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hnI : 4 * C ^ 2 * (∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) /
          (∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) + 1 ≤
          max (max m 1) (4 * C ^ 2 * (∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) /
          (∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) + 1) := le_max_right _ _
      generalize max (max m 1) (4 * C ^ 2 * (∫ z, D.indicator (fun z => f z ^ 2 * wt z) z) /
          (∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2)) + 1) = n at hn1 hnm hnI
      generalize hI : ∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) = I at hcon hnI
      generalize hK : ∫ z, D.indicator (fun z => f z ^ 2 * wt z) z = K at hK0 hnI
      have hnpos : 0 < n := by linarith
      obtain ⟨hGnc, hGns⟩ := G_props f hf hnpos
      have hmono : I ≤ ∫ z, cut n z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) := by
        rw [← hI]
        apply integral_mono (hGc.integrable_of_hasCompactSupport hGs)
          (hGnc.integrable_of_hasCompactSupport hGns)
        intro z
        have h1 := cut_mono hm hnm z
        have h2 := cut_nonneg m z
        have h3 : cut m z ^ 2 ≤ cut n z ^ 2 := by nlinarith
        have h4 : 0 ≤ pd f 1 z ^ 2 + pd f Complex.I z ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right h3 h4
      have hbd := main_ineq f μ hf hΔ hC hnpos hint
      rw [hK] at hbd
      have h4 : 4 * C ^ 2 * K < n * I := by
        have : 4 * C ^ 2 * K / I < n := by linarith
        rwa [div_lt_iff₀ hcon] at this
      have h5 : 4 * (C / n) ^ 2 * K < I := by
        rw [div_pow]
        have hn2 : n ≤ n ^ 2 := by nlinarith
        have e : 4 * (C ^ 2 / n ^ 2) * K = 4 * C ^ 2 * K / n ^ 2 := by ring
        rw [e, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have heq : ∫ z, cut m z ^ 2 * (pd f 1 z ^ 2 + pd f Complex.I z ^ 2) = 0 :=
      le_antisymm hle (integral_nonneg hGnn)
    intro z
    by_contra hz
    have := hGc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hGs hGnn hz
    linarith
  have hgrad : ∀ z ∈ D, fderiv ℝ f z = 0 := by
    intro z hz
    have hz' := (mem_D_iff z).mp hz
    have hm : (0 : ℝ) < max 1 (-Real.log (1 - nsq z)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 := hGzero _ hm z
    rw [cut_one hm z hz' (le_max_right _ _)] at h1
    have hq1 : pd f 1 z ^ 2 = 0 := by
      nlinarith [sq_nonneg (pd f 1 z), sq_nonneg (pd f Complex.I z)]
    have hq2 : pd f Complex.I z ^ 2 = 0 := by
      nlinarith [sq_nonneg (pd f 1 z), sq_nonneg (pd f Complex.I z)]
    have hp1 : pd f 1 z = 0 := (pow_eq_zero_iff (by norm_num)).mp hq1
    have hp2 : pd f Complex.I z = 0 := (pow_eq_zero_iff (by norm_num)).mp hq2
    unfold pd at hp1 hp2
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hp1, hp2]
    simp
  have h0 : (0 : ℂ) ∈ D := by
    rw [mem_D_iff, nsq]
    simp
  have hconst : ∀ z ∈ D, f z = f 0 := by
    intro z hz
    exact D_open.is_const_of_fderiv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (hf.differentiableOn (by norm_num)) (fun w hw => hgrad w hw) hz h0
  have hae : f =ᵐ[hypVol] fun _ => f 0 := by
    have h1 : ∀ᵐ z ∂(volume.restrict D), f z = f 0 :=
      ae_restrict_of_forall_mem D_open.measurableSet hconst
    unfold hypVol
    exact (withDensity_absolutelyContinuous _ _).ae_le h1
  have hc := hL.ae_eq hae
  rw [memLp_const_iff (by norm_num) (by norm_num)] at hc
  rcases hc with hc | hc
  · intro z hz
    rw [hconst z hz, hc]
  · rw [hypVol_univ] at hc
    exact absurd hc (lt_irrefl _)

end mo427459

theorem OMA.solution : type_of% @OMA.S_mo_427459.main := by
  intro μ κ
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ h1 h2 hL1 hL2 hs1 hs2 z hz
    have hd : ∀ w ∈ D, hypLap (fun x => f₁ x - f₂ x) w = μ ^ 2 * (f₁ w - f₂ w) := by
      intro w hw
      have c1 : ContDiffAt ℝ 2 f₁ w := h1.contDiffAt (mo427459.D_open.mem_nhds hw)
      have c2 : ContDiffAt ℝ 2 f₂ w := h2.contDiffAt (mo427459.D_open.mem_nhds hw)
      have e : (fun x => f₁ x - f₂ x) = f₁ - f₂ := rfl
      have h1' := hs1 w hw
      have h2' := hs2 w hw
      unfold hypLap at h1' h2' ⊢
      rw [e, c1.laplacian_sub c2]
      linear_combination h1' - h2'
    have := mo427459.part1 μ (fun x => f₁ x - f₂ x) (h1.sub h2) (hL1.sub hL2) hd z hz
    linarith
  · set s : ℝ := 1 / 2 + Real.sqrt (1 / 4 + μ ^ 2) with hs
    have hss : s * (s - 1) = μ ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 4 + μ ^ 2 by positivity)
      rw [hs]
      nlinarith
    have hsm : ContDiffOn ℝ ∞ (fun w => mo427459.Pk w ^ s) D := fun z hz =>
      ((Real.contDiffAt_rpow_const_of_ne (mo427459.Pk_pos z hz).ne').comp z
        (mo427459.Pk_smooth z hz)).contDiffWithinAt
    have hs2 : ∀ z ∈ D, ContDiffAt ℝ 2 (fun w => mo427459.Pk w ^ s) z := fun z hz =>
      (Real.contDiffAt_rpow_const_of_ne (mo427459.Pk_pos z hz).ne').comp z
        (mo427459.Pk_harm z hz).1
    have hlapH : ∀ z ∈ D, hypLap (fun w => mo427459.Pk w ^ s) z =
        μ ^ 2 * mo427459.Pk z ^ s := by
      intro z hz
      rw [mo427459.h_lap s z hz, hss]
    have h0D : (0 : ℂ) ∈ D := by
      rw [mo427459.mem_D_iff, mo427459.nsq]
      simp
    have hP0 : mo427459.Pk 0 = 1 := by
      rw [mo427459.Pk_eq]
      simp
    refine ⟨fun w => mo427459.Pk w ^ s, hsm, ⟨0, h0D, by simp [hP0]⟩, ?_, hlapH, ?_⟩
    · intro hmem
      have := mo427459.part1 μ (fun w => mo427459.Pk w ^ s)
        (fun z hz => (hs2 z hz).contDiffWithinAt) hmem hlapH 0 h0D
      simp [hP0] at this
    · intro f hf hsf t z hz
      have c1 : ContDiffAt ℝ 2 f z := hf.contDiffAt (mo427459.D_open.mem_nhds hz)
      have c2 : ContDiffAt ℝ 2 (fun w => mo427459.Pk w ^ s) z := hs2 z hz
      have e : (fun w => f w + t * mo427459.Pk w ^ s) =
          f + t • (fun w => mo427459.Pk w ^ s) := by
        funext w
        simp [smul_eq_mul]
      have h1 := hsf z hz
      have h2 := hlapH z hz
      unfold hypLap at h1 h2 ⊢
      rw [e, ContDiffAt.laplacian_add (f₂ := t • (fun w => mo427459.Pk w ^ s)) c1
        (c2.const_smul t), InnerProductSpace.laplacian_smul t c2]
      simp only [smul_eq_mul]
      linear_combination h1 + t * h2
