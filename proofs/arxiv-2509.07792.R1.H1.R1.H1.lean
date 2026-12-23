import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H1

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

noncomputable def q0 (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

def q1 (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

def q2 (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

theorem q3 {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

theorem q4 {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

theorem q5 {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (q1 a b c d)) : BI F a b c d := by
  refine ⟨q3 hF hab ?_, q3 hF hab ?_, q4 hF hcd ?_, q4 hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

theorem q6 {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    q0 (fun s => F s + G s) a b c d = q0 F a b c d + q0 G a b c d := by
  unfold q0
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

theorem q7 (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    q0 (fun s => r * F s) a b c d = r * q0 F a b c d := by
  unfold q0
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem q8 {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ s, BI (F i) a b c d) :
    q0 (fun z => ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, q0 (F i) a b c d := by
  unfold q0
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h1),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h2),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h3),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem q9 {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ q1 a b c d, F s = G s) : q0 F a b c d = q0 G a b c d := by
  unfold q0
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

theorem q10 {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (q2 a b c d)) : q0 F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ q2 a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [q0] using h

theorem q11 {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem q12 {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem q13 {ρ : ℂ} {e : ℝ} (he : e ≠ ρ.im) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I - ρ)⁻¹ = log (b + e * I - ρ) - log (a + e * I - ρ) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I - ρ) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, ne_eq]
    intro h
    exact he (by linarith)
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I - ρ))
      (((x : ℂ) + e * I - ρ)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I - ρ) 1 x := by
      have := (((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne x)
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))

theorem q14 {ρ : ℂ} {e : ℝ} (he : ρ.re < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (e + d * I - ρ) - log (e + c * I - ρ) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I - ρ) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I - ρ))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I - ρ) I y := by
      have := ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne y)
    simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))

theorem q15 {ρ : ℂ} {e : ℝ} (he : e < ρ.re) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (ρ - e - d * I) - log (ρ - e - c * I) := by
  have hne : ∀ y : ℝ, (ρ - e - y * I) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, sub_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (ρ - e - t * I))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ρ - e - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (ρ - e)
      simpa using this
    have := h1.clog_real (hne y)
    have hz : ((e : ℂ) + y * I - ρ) ≠ 0 := by
      intro h0
      apply slitPlane_ne_zero (hne y)
      linear_combination -h0
    convert this using 1
    rw [show ρ - (e : ℂ) - y * I = -((e : ℂ) + y * I - ρ) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h0 => ?_))
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

theorem q16 {ρ : ℂ} {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : q0 (fun s => (s - ρ)⁻¹) a b c d = 2 * π * I := by
  unfold q0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    q13 (ne_of_lt hc) a b, q13 (ne_of_gt hd) a b, q14 hb c d, q15 ha c d]
  have h1 := q11 (q := a + d * I - ρ) (by simp; linarith)
  have h0 := q12 (q := a + c * I - ρ) (by simp; linarith)
  rw [show -((a : ℂ) + d * I - ρ) = ρ - a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I - ρ) = ρ - a - c * I by ring] at h0
  linear_combination h1 - h0


theorem q17 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    q2 a b c d ⊆ Metric.ball ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)
      ((b - a) + (d - c) + 1) := by
  intro s hs
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
  rw [Metric.mem_ball, Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).re =
      s.re - (a + b) / 2 := by simp
  have him : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).im =
      s.im - (c + d) / 2 := by simp
  rw [hre, him]
  have e1 : |s.re - (a + b) / 2| ≤ (b - a) / 2 := by rw [abs_le]; constructor <;> linarith
  have e2 : |s.im - (c + d) / 2| ≤ (d - c) / 2 := by rw [abs_le]; constructor <;> linarith
  linarith

theorem q18 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    q1 a b c d ⊆ q2 a b c d := by
  rintro s (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, hcd⟩⟩
  · exact ⟨h1, by rw [h2]; exact ⟨hcd, le_rfl⟩⟩
  · exact ⟨by rw [h2]; exact ⟨le_rfl, hab⟩, h1⟩
  · exact ⟨by rw [h2]; exact ⟨hab, le_rfl⟩, h1⟩

theorem q19 {u : ℂ} {a b c d : ℝ} (hu : u ∈ q2 a b c d)
    (h : ¬ (a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d)) : u ∈ q1 a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hu
  by_cases ha : u.re = a
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inl ha⟩
  by_cases hb : u.re = b
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hb⟩
  by_cases hc : u.im = c
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inl hc⟩
  by_cases hd : u.im = d
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inr hd⟩
  exfalso
  exact h ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb, lt_of_le_of_ne h3 (Ne.symm hc),
    lt_of_le_of_ne h4 hd⟩

theorem q20 (i s : ℂ) : logDeriv (fun x : ℂ => x - i) s = 1 / (s - i) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

theorem q21 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ∀ z, analyticOrderAt f z ≠ ⊤)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hb : ∀ z ∈ q1 a b c d, f z ≠ 0) :
    q0 (logDeriv f) a b c d =
      2 * π * I * ∑ᶠ u ∈ {u : ℂ | u ∈ q2 a b c d ∧ f u = 0}, (analyticOrderNatAt f u : ℂ) := by
  classical
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  set c0 : ℂ := (((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I with hc0
  set r : ℝ := (b - a) + (d - c) + 1 with hr
  set U : Set ℂ := Metric.ball c0 r with hU
  have hRU : q2 a b c d ⊆ U := q17 hab.le hcd.le
  have hBR : q1 a b c d ⊆ q2 a b c d := q18 a b c d hab.le hcd.le
  have hanU : AnalyticOnNhd ℂ f U := han.mono (subset_univ U)
  have hfinD : (MeromorphicOn.divisor f U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite (han.mono (subset_univ _)).meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(han u trivial).meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hanU.meromorphicOn.extract_zeros_poles hord hfinD
  set D := MeromorphicOn.divisor f U with hD
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanU
  have hPan : ∀ x, AnalyticAt ℂ P x := fun x => Function.FactorizedRational.analyticAt (hDnn x)
  have hDval : ∀ u ∈ U, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hanU hu, ← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast,
      WithTop.untop₀_coe]
  have hDne : ∀ u ∈ U, (D u ≠ 0 ↔ f u = 0) := by
    intro u hu
    rw [hDval u hu, Nat.cast_ne_zero]
    have h1 := (han u trivial).analyticOrderAt_eq_zero
    rw [← Nat.cast_analyticOrderNatAt (hfin u), Nat.cast_eq_zero] at h1
    rw [ne_eq, h1, not_not]
  have heqU : EqOn f (P • g) U := by
    intro x hx
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hfg) x hx
    have h2 : f =ᶠ[𝓝[≠] x] (P • g) := by
      filter_upwards [h1, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx)] with z hz hzU
      exact hz.resolve_right (not_not_intro hzU)
    have t1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      (hf x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (P • g) (𝓝[≠] x) (𝓝 ((P • g) x)) :=
      ((hPan x).continuousAt.smul (hg_an x hx).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h2) t2
  set Fs := hfinD.toFinset with hFs
  have hFsU : ∀ i ∈ Fs, i ∈ U := by
    intro i hi
    exact D.supportWithinDomain (hfinD.mem_toFinset.1 hi)
  have hFs0 : ∀ i ∈ Fs, f i = 0 := by
    intro i hi
    exact (hDne i (hFsU i hi)).1 (hfinD.mem_toFinset.1 hi)
  have hsi : ∀ s ∈ q1 a b c d, ∀ i ∈ Fs, s ≠ i := by
    intro s hs i hi h
    exact hb s hs (h ▸ hFs0 i hi)
  have hPfun : P = fun x => ∏ i ∈ Fs, (x - i) ^ D i := by
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfinD]
    funext x
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro u hu
    rw [hFs, Set.Finite.coe_toFinset]
    intro h0
    apply hu
    simp [h0]
  have hlog : ∀ s ∈ q1 a b c d,
      logDeriv f s = ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ + logDeriv g s := by
    intro s hs
    have hsU : s ∈ U := hRU (hBR hs)
    have hev : f =ᶠ[𝓝 s] (fun z => P z * g z) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hsU) fun z hz => heqU hz
    have hfs : f s = P s * g s := heqU hsU
    have hPs : P s ≠ 0 := by
      intro h0
      apply hb s hs
      rw [hfs, h0, zero_mul]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hPs (hg_ne ⟨s, hsU⟩)
      (hPan s).differentiableAt (hg_an s hsU).differentiableAt]
    congr 1
    rw [hPfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hsi' : s - i ≠ 0 := sub_ne_zero.mpr (hsi s hs i hi)
      rw [logDeriv_fun_zpow (f := fun x : ℂ => x - i) (by fun_prop), q20, one_div]
    · intro i hi
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hsi s hs i hi))
    · intro i hi
      exact (differentiableAt_id.sub_const i).zpow (Or.inl (sub_ne_zero.mpr (hsi s hs i hi)))
  have hgd : DifferentiableOn ℂ (logDeriv g) (q2 a b c d) := by
    intro s hs
    have hsU := hRU hs
    have h1 : DifferentiableAt ℂ (fun z => deriv g z / g z) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hBIi : ∀ i ∈ Fs, BI (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d := by
    intro i hi
    refine q5 hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIsum : BI (fun s => ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹) a b c d := by
    refine q5 hab.le hcd.le ?_
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIg : BI (logDeriv g) a b c d :=
    q5 hab.le hcd.le (hgd.continuousOn.mono hBR)
  have hwind : ∀ i ∈ Fs, q0 (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d =
      if i ∈ q2 a b c d then (D i : ℂ) * (2 * π * I) else 0 := by
    intro i hi
    rw [q7]
    split_ifs with hiR
    · have hint : a < i.re ∧ i.re < b ∧ c < i.im ∧ i.im < d := by
        by_contra hcon
        exact hb i (q19 hiR hcon) (hFs0 i hi)
      rw [q16 hint.1 hint.2.1 hint.2.2.1 hint.2.2.2]
    · rw [q10 hab.le hcd.le, mul_zero]
      intro s hs
      have hs' : s - i ≠ 0 := by
        intro h0
        apply hiR
        rw [← sub_eq_zero.mp h0]
        exact hs
      exact ((differentiableAt_id.sub_const i).inv hs').differentiableWithinAt
  rw [q9 hab.le hcd.le hlog, q6 hBIsum hBIg, q10 hab.le hcd.le hgd, add_zero,
    q8 Fs _ hBIi, Finset.sum_congr rfl hwind, ← Finset.sum_filter]
  have hset : {u : ℂ | u ∈ q2 a b c d ∧ f u = 0} = ↑(Fs.filter (· ∈ q2 a b c d)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hFs, Set.Finite.mem_toFinset,
      Function.mem_support]
    constructor
    · rintro ⟨huR, hu0⟩
      exact ⟨(hDne u (hRU huR)).2 hu0, huR⟩
    · rintro ⟨hu0, huR⟩
      exact ⟨huR, (hDne u (hRU huR)).1 hu0⟩
  rw [hset, finsum_mem_coe_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huU : u ∈ U := hRU (Finset.mem_filter.1 hu).2
  rw [hDval u huU]
  push_cast
  ring

noncomputable def q22 (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def q23 : ℝ → ℂ := Set.indicator (Ioi 1) q22

theorem q24 {u : ℝ} (hu : 0 ≤ u) : ‖q22 u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [q22, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem q25 : Measurable q22 := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem q26 {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => q22 t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    q25.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact q24 (le_of_lt (lt_trans ha ht))

theorem q27 {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem q28 (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + q22 t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, q22]
  push_cast
  ring

theorem q29 {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), q22 t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => q28 s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (q26 hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem q30 (s : ℂ) :
    mellin q23 (-s) = ∫ t in Ioi (1 : ℝ), q22 t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • q23 t =
      Set.indicator (Ioi 1) (fun t : ℝ => q22 t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [q23, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [q23, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem q31 (t : ℝ) : ‖q23 t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [q23, Set.indicator_of_mem ht]
    exact q24 (le_of_lt (lt_trans one_pos ht))
  · rw [q23, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem q32 {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin q23 (-z)) s := by
  have hmeas : Measurable q23 := q25.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn q23 (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => q31 t)
  have h1 : q23 =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact q31 t
  have h2 : q23 =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [q23, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem q33 {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), q22 t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin q23 (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (q32 hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [q27 hz, q29 hz, q30]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [q30]


noncomputable def q34 (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem q35 : Differentiable ℂ q34 :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

theorem q36 (s : ℂ) : q34 (1 - s) = q34 s := by
  unfold q34
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem q37 : q34 1 = 1 := by
  simp [q34]

theorem q38 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    q34 s = s * (s - 1) * completedRiemannZeta s := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [q34, completedRiemannZeta_eq]
  field_simp
  ring

theorem q39 {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl
  simp at hs

theorem q40 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    q34 s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h0 := q39 hs
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [q38 h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

theorem q41 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    q34 s ≠ 0 := by
  rw [q40 hs h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (q39 hs) (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hs)) hz

theorem q42 {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) : q34 s ≠ 0 :=
  q41 (by linarith) h1 (riemannZeta_ne_zero_of_one_le_re hs)

theorem q43 {s : ℂ} (hs : s.re ≤ 0) (h0 : s ≠ 0) : q34 s ≠ 0 := by
  rw [← q36]
  refine q42 (by simp; linarith) ?_
  intro h
  apply h0
  linear_combination -h

theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : (π : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : -(conj s) / 2 = conj (-s / 2) := by rw [map_div₀, map_neg, h2]
  have e2 : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [Gammaℝ_def, Gammaℝ_def, e1, e2, cpow_conj _ _ harg, conj_ofReal, Gamma_conj, map_mul]

theorem q45 (s : ℂ) : q34 (conj s) = conj (q34 s) := by
  have hA : AnalyticOnNhd ℂ q34 univ := fun z _ => q35.analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => conj (q34 (conj z))) univ := by
    intro z _
    have hd : Differentiable ℂ (fun z => conj (q34 (conj z))) := by
      intro w
      have := (q35 (conj w)).conj_conj
      rw [conj_conj] at this
      exact this
    exact hd.analyticAt z
  have hev : q34 =ᶠ[𝓝 2] (fun z => conj (q34 (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hc : 1 < (conj z).re := by simpa using hz'
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hc1 : conj z ≠ 1 := by
      intro h
      apply hz1
      rw [← conj_conj z, h, map_one]
    rw [q40 (by linarith) hz1, q40 (by linarith) hc1, riemannZeta_conj,
      Gammaℝ_conj]
    simp only [map_mul, map_sub, map_one, conj_conj]
  have := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ _) hev
    (mem_univ s)
  rw [this]
  simp

theorem q46 (z : ℂ) : analyticOrderAt q34 z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ q34 univ := fun z _ => q35.analyticAt z
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1)
    (mem_univ z) ?_
  rw [(hA 1 trivial).analyticOrderAt_eq_zero.2 (by rw [q37]; exact one_ne_zero)]
  exact ENat.zero_ne_top

theorem q47 {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have hf : (conj ∘ f ∘ conj) = f := by
    funext w
    simp [Function.comp, h]
  by_cases hd : DifferentiableAt ℂ f z
  · have := hd.hasDerivAt.conj_conj
    rw [hf] at this
    exact this.deriv
  · have hd' : ¬ DifferentiableAt ℂ f (conj z) := by
      intro h'
      apply hd
      have := h'.conj_conj
      rw [hf, conj_conj] at this
      exact this
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]

theorem q48 {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    logDeriv f (conj z) = conj (logDeriv f z) := by
  rw [logDeriv_apply, logDeriv_apply, q47 h, h, map_div₀]

theorem q49 {f : ℂ → ℂ} (h : ∀ z, f (1 - z) = f z) (z : ℂ) :
    logDeriv f (1 - z) = -logDeriv f z := by
  have hd := deriv_comp_const_sub f 1 z
  simp only [h] at hd
  rw [logDeriv_apply, logDeriv_apply, h]
  have hd' : deriv f (1 - z) = -deriv f z := by linear_combination hd
  rw [hd', neg_div]

theorem q50 {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ = σ * (1 / (σ - 1) + ∫ t in Ioi (1 : ℝ), q22 t * (t : ℂ) ^ (-((σ : ℂ) + 1))) := by
  have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hσne : (σ : ℂ) ≠ 1 := fun h => hσ1 (by rw [h, sub_self])
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin q23 (-z)) with hF
  have hFc : ContinuousAt F σ := by
    refine (differentiableAt_id.mul (DifferentiableAt.add ?_
      (q32 (by simpa using h0)))).continuousAt
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const 1) hσ1
  have hζ : ContinuousAt riemannZeta σ := (differentiableAt_riemannZeta hσne).continuousAt
  have hseq : Tendsto (fun n : ℕ => (σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
      (𝓝 (σ : ℂ)) := by
    have h2 := (((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
      I).const_add (σ : ℂ)
    simpa using h2
  have heq : ∀ n : ℕ, riemannZeta ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) =
      F ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) := by
    intro n
    have hre : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).re := by simpa using h0
    have him : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      positivity
    rw [q33 hre him, hF]
    simp only
    rw [q30]
  have hlim := tendsto_nhds_unique (hζ.tendsto.comp hseq)
    ((hFc.tendsto.comp hseq).congr fun n => (heq n).symm)
  rw [hlim, hF]
  simp only
  rw [q30]

theorem q51 {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  have hint := q26 (s := (σ : ℂ)) (by simpa using h0) one_pos
  set J := ∫ t in Ioi (1 : ℝ), q22 t * (t : ℂ) ^ (-((σ : ℂ) + 1)) with hJ
  have hJre : J.re ≤ 0 := by
    have e := integral_re hint
    simp only [RCLike.re_to_complex] at e
    rw [hJ, ← e]
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have hc : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]
      push_cast
      ring_nf
    rw [hc, q22, ← ofReal_mul, ofReal_re]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
  have hre : (riemannZeta σ).re = σ * (1 / (σ - 1) + J.re) := by
    rw [q50 h0 h1, ← hJ, re_ofReal_mul, add_re]
    congr 2
    rw [show (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hneg : 1 / (σ - 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  intro h
  rw [h, zero_re] at hre
  nlinarith

theorem q52 {x : ℝ} (hx1 : 1 / 2 ≤ x) : q34 x ≠ 0 := by
  have hre : 0 < (x : ℂ).re := by simp; linarith
  rcases lt_trichotomy x 1 with h | h | h
  · refine q41 hre ?_ (q51 (by linarith) h)
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith
  · rw [h, ofReal_one, q37]
    exact one_ne_zero
  · refine q42 (by simp; linarith) ?_
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith

theorem q53 (x : ℝ) : q34 x ≠ 0 := by
  by_cases hx : 1 / 2 ≤ x
  · exact q52 hx
  · have := q52 (x := 1 - x) (by linarith)
    rwa [ofReal_sub, ofReal_one, q36] at this

theorem Gammaℝ_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    refine (differentiableAt_Gamma (s / 2) ?_).comp s (differentiableAt_id.div_const 2)
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := by
    funext z
    rw [Gammaℝ_def]
  rw [this]
  exact h1.mul h2

theorem q54 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    q34 =ᶠ[𝓝 s] (fun z => z * (z - 1) * Gammaℝ z * riemannZeta z) := by
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {1}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  filter_upwards [hopen.mem_nhds ⟨hs, h1⟩] with z hz
  exact q40 hz.1 hz.2

theorem q55 {ρ : ℂ} (hs : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt q34 ρ = analyticOrderNatAt riemannZeta ρ := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh : AnalyticAt ℂ (fun z => z * (z - 1) * Gammaℝ z) ρ := by
    have hd : DifferentiableOn ℂ (fun z => z * (z - 1) * Gammaℝ z) {z : ℂ | 0 < z.re} := by
      intro z hz
      exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (Gammaℝ_differentiableAt hz)).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hs)
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ h1
  have hh0 : analyticOrderAt (fun z => z * (z - 1) * Gammaℝ z) ρ = 0 :=
    hh.analyticOrderAt_eq_zero.2 (mul_ne_zero (mul_ne_zero (q39 hs)
      (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs))
  have hev := q54 hs h1
  have e : analyticOrderAt q34 ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hev]
    have := analyticOrderAt_mul hh hζ
    simp only [Pi.mul_def] at this
    rw [this, hh0, zero_add]
  unfold analyticOrderNatAt
  rw [e]

theorem q56 {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    ∀ z ∈ q1 (-1) 2 0 T, q34 z ≠ 0 := by
  rintro z (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩)
  · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h3])
    rw [this]
    exact q53 _
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_im] at h3
      linarith
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_im] at h3
      linarith
    by_cases hre : 0 < z.re
    · exact q41 hre hz1 (fun h => hzT z h h3)
    · exact q43 (not_lt.mp hre) hz0
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_re] at h3
      norm_num at h3
    exact q43 (by rw [h3]; norm_num) hz0
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_re] at h3
      norm_num at h3
    exact q42 (by rw [h3]; norm_num) hz1

theorem q57 {T : ℝ} :
    {u : ℂ | u ∈ q2 (-1) 2 0 T ∧ q34 u = 0} =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  ext u
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hx⟩
    have him : u.im ≠ 0 := by
      intro h0
      apply q53 u.re
      have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      rw [← this]
      exact hx
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_im] at him
      exact him rfl
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at him
      exact him rfl
    have hre : 0 < u.re := by
      by_contra hc
      exact q43 (not_lt.mp hc) hu0 hx
    refine ⟨?_, lt_of_le_of_ne h3 (Ne.symm him), h4⟩
    by_contra hz
    exact q41 hre hu1 hz hx
  · rintro ⟨hz, h0, hT'⟩
    have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
    have hre1 : u.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at h0
      exact lt_irrefl _ h0
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨h0.le, hT'⟩⟩, ?_⟩
    rw [q40 hre0 hu1, hz, mul_zero]

theorem q58 (T : ℝ) :
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ) : ℝ) : ℂ) =
      ∑ᶠ u ∈ {u : ℂ | u ∈ q2 (-1) 2 0 T ∧ q34 u = 0}, (analyticOrderNatAt q34 u : ℂ) := by
  rw [OMA.R_arxiv_2509_07792_R1.ofReal_finsum_mem, q57]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, _⟩ := hρ
  have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
  have hu1 : ρ ≠ 1 := by
    intro h
    rw [h, one_im] at h0
    exact lt_irrefl _ h0
  rw [q55 hre0 hu1]
  push_cast
  rfl

theorem q59 : Continuous (deriv q34) :=
  continuous_iff_continuousAt.2 fun z => (q35.analyticAt z).deriv.continuousAt

theorem q60 {z : ℂ} (hz : q34 z ≠ 0) : ContinuousAt (logDeriv q34) z :=
  q59.continuousAt.div (q35 z).continuousAt hz

theorem q61 {F : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => F (γ t)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact ((hF t ht).comp hγ.continuousAt).continuousWithinAt

theorem q62 {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm imCLM hf
  simpa using this.symm

theorem q63 {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm reCLM hf
  simpa using this.symm

theorem q64 (x : ℝ) : (logDeriv q34 (x : ℂ)).im = 0 := by
  have h := q48 q45 (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem q65 (y : ℝ) :
    (logDeriv q34 (((-1 : ℝ) : ℂ) + y * I)).re = -(logDeriv q34 (((2 : ℝ) : ℂ) + y * I)).re := by
  have e : ((-1 : ℝ) : ℂ) + y * I = 1 - conj (((2 : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> norm_num
  rw [e, q49 q36, q48 q45, neg_re, conj_re]

theorem q66 (T x : ℝ) :
    (logDeriv q34 ((x : ℂ) + T * I)).im = (logDeriv q34 (((1 - x : ℝ) : ℂ) + T * I)).im := by
  have e : (x : ℂ) + T * I = 1 - conj (((1 - x : ℝ) : ℂ) + T * I) := by
    apply Complex.ext <;> simp
  rw [e, q49 q36, q48 q45, neg_im, conj_im, neg_neg]

theorem q67 {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    π * (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      (∫ y in (0 : ℝ)..T, (logDeriv q34 (((2 : ℝ) : ℂ) + y * I)).re) -
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv q34 ((x : ℂ) + T * I)).im := by
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  have hne := q56 hT hzT
  have hB := q21 q35 q46 (a := -1) (b := 2) (c := 0) (d := T)
    (by norm_num) hT hne
  rw [← q58 T, ← hN] at hB
  have hcont : ContinuousOn (logDeriv q34) (q1 (-1) 2 0 T) := fun z hz =>
    (q60 (hne z hz)).continuousWithinAt
  have hBI := q5 (a := -1) (b := 2) (c := 0) (d := T) (by norm_num) hT.le hcont
  have him := congrArg Complex.im hB
  unfold q0 at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, q62 hBI.h1, q62 hBI.h2, q63 hBI.h3,
    q63 hBI.h4] at him
  have e1 : ∀ x : ℝ, (logDeriv q34 ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact q64 x
  simp only [e1, q65, intervalIntegral.integral_zero, intervalIntegral.integral_neg] at him
  have htopc : ContinuousOn (fun x : ℝ => (logDeriv q34 ((x : ℂ) + T * I)).im) (Icc (-1) 2) := by
    intro x hx
    have hz : q34 ((x : ℂ) + T * I) ≠ 0 := hne _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hγ : ContinuousAt (fun x : ℝ => (x : ℂ) + T * I) x := by fun_prop
    exact (Complex.continuous_im.continuousAt.comp
      ((q60 hz).comp_of_eq hγ rfl)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun x : ℝ => (logDeriv q34 ((x : ℂ) + T * I)).im) volume (-1)
      (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun x : ℝ => (logDeriv q34 ((x : ℂ) + T * I)).im) volume (1 / 2)
      2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at him
  have hrefl : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv q34 ((x : ℂ) + T * I)).im =
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv q34 ((x : ℂ) + T * I)).im := by
    have hc : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv q34 ((x : ℂ) + T * I)).im =
        ∫ x in (-1 : ℝ)..(1 / 2), (fun u : ℝ => (logDeriv q34 ((u : ℂ) + T * I)).im) (1 - x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact q66 T x
    rw [hc, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (logDeriv q34 ((u : ℂ) + T * I)).im) 1]
    norm_num
  rw [hrefl] at him
  have hr : (2 * (π : ℂ) * I * (N : ℂ)).im = 2 * π * N := by simp
  rw [hr] at him
  linarith

noncomputable def q68 (s : ℂ) : ℂ := -((Real.log π : ℝ) : ℂ) / 2 + digamma (s / 2) / 2

noncomputable def q69 (s : ℂ) : ℂ := (s - 0)⁻¹ + (s - 1)⁻¹

theorem q70 {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  rw [div_ofNat_re]
  linarith

theorem q71 {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gamma w := by
  refine differentiableAt_Gamma w fun m hm => ?_
  have := congrArg Complex.re hm
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem q72 {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ digamma w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (q71 hz).differentiableWithinAt
  have hdd : DifferentiableAt ℂ (deriv Gamma) w :=
    (hd.deriv hopen).differentiableAt (hopen.mem_nhds hw)
  rw [digamma_def]
  show DifferentiableAt ℂ (fun z => deriv Gamma z / Gamma z) w
  exact hdd.div (q71 hw) (Gamma_ne_zero_of_re_pos hw)

theorem q73 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ q68 s := by
  have h : DifferentiableAt ℂ (fun z : ℂ => digamma (z / 2)) s :=
    (q72 (q70 hs)).comp s (differentiableAt_id.div_const 2)
  show DifferentiableAt ℂ (fun z : ℂ => -((Real.log π : ℝ) : ℂ) / 2 + digamma (z / 2) / 2) s
  exact (differentiableAt_const _).add (h.div_const 2)

theorem q74 (w : ℂ) : digamma (conj w) = conj (digamma w) := by
  rw [digamma_def]
  exact q48 Gamma_conj w

theorem q75 (s : ℂ) : q68 (conj s) = conj (q68 s) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [q68, q68, e, q74, map_add, map_div₀, map_div₀, map_neg, conj_ofReal, h2]

theorem q76 (x : ℝ) : (q68 (x : ℂ)).im = 0 := by
  have h := q75 (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem q77ℝ {s : ℂ} (hs : 0 < s.re) : logDeriv Gammaℝ s = q68 s := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := funext Gammaℝ_def
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [Gammaℝ_def] at hG
  have hc : (π : ℂ) ^ (-s / 2) ≠ 0 := left_ne_zero_of_mul hG
  have hg : Gamma (s / 2) ≠ 0 := right_ne_zero_of_mul hG
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2))
      ((π : ℂ) ^ (-s / 2) * log π * (-1 / 2)) s :=
    ((hasDerivAt_id' s).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (q71 (q70 hs)).comp s (differentiableAt_id.div_const 2)
  rw [hfun, logDeriv_mul s hc hg h1.differentiableAt h2]
  have e1 : logDeriv (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s = -((Real.log π : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, h1.deriv, ofReal_log Real.pi_pos.le]
    field_simp
  have e2 : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) / 2 := by
    have hc2 := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (q71 (q70 hs)) (differentiableAt_id.div_const 2)
    have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      rw [deriv_div_const, deriv_id'']
    rw [show (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ fun z : ℂ => z / 2 from rfl, hc2, hd,
      digamma_def]
    ring
  rw [e1, e2, q68]

theorem q78 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv q34 s = q69 s + q68 s + logDeriv riemannZeta s := by
  have h0 := q39 hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  have hdG := Gammaℝ_differentiableAt hs
  have hdζ := differentiableAt_riemannZeta h1
  rw [(logDeriv_congr_nhds (q54 hs h1)).eq_of_nhds]
  rw [logDeriv_mul (f := fun z => z * (z - 1) * Gammaℝ z) (g := riemannZeta) s
    (mul_ne_zero (mul_ne_zero h0 hs1) hG) hz (by fun_prop) hdζ]
  rw [logDeriv_mul (f := fun z => z * (z - 1)) (g := Gammaℝ) s (mul_ne_zero h0 hs1) hG
    (by fun_prop) hdG]
  rw [logDeriv_mul (f := fun z => z) (g := fun z => z - 1) s h0 hs1 (by fun_prop) (by fun_prop)]
  rw [logDeriv_id', q20, q77ℝ hs, q69, sub_zero]
  ring

theorem q79 {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have hd : ContinuousAt (deriv riemannZeta) s :=
    (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds h1)
  exact hd.div (differentiableAt_riemannZeta h1).continuousAt hz

theorem q80 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ContinuousAt q69 s := by
  show ContinuousAt (fun z : ℂ => (z - 0)⁻¹ + (z - 1)⁻¹) s
  exact ((continuousAt_id.sub continuousAt_const).inv₀ (by simpa using h0)).add
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h1))

theorem q81 {T : ℝ} (hT : 0 < T) :
    (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg + (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg = π := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + T * I with hzdef
  have hz : z.im = T := by simp [z]
  have e : z - 1 = -(conj z) := by
    apply Complex.ext <;> norm_num [z]
  have hci : (conj z).im < 0 := by
    rw [conj_im, hz]
    linarith
  rw [sub_zero, e, arg_neg_eq_arg_add_pi_of_im_neg hci, arg_conj]
  have : z.arg ≠ π := by
    intro h
    rw [arg_eq_pi_iff, hz] at h
    linarith [h.2]
  rw [if_neg this]
  ring

theorem q82 (T : ℝ) :
    (∫ y in (0 : ℝ)..T, q69 (((2 : ℝ) : ℂ) + y * I)).re =
      (((2 : ℝ) : ℂ) + T * I - 0).arg + (((2 : ℝ) : ℂ) + T * I - 1).arg := by
  have i1 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 0)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
  have i2 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 1)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
    norm_num at this
  have h1 := q14 (ρ := 0) (e := 2) (by simp) 0 T
  have h2 := q14 (ρ := 1) (e := 2) (by norm_num) 0 T
  rw [intervalIntegral.integral_const_mul] at h1 h2
  have hre : ∀ w : ℂ, w.re = (I * w).im := fun w => by simp
  simp only [q69]
  rw [intervalIntegral.integral_add i1 i2, hre, mul_add, h1, h2]
  have e0 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 0 = ((2 : ℝ) : ℂ) := by simp
  have e1 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 1 = ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [e0, e1, add_im, sub_im, sub_im, log_im, log_im, log_im, log_im,
    arg_ofReal_of_nonneg (by norm_num), arg_ofReal_of_nonneg (by norm_num)]
  ring

theorem q83 {T : ℝ} (hT : 0 < T) :
    (∫ x in (1 / 2 : ℝ)..2, q69 ((x : ℂ) + T * I)).im =
      ((((2 : ℝ) : ℂ) + T * I - 0).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg) +
        ((((2 : ℝ) : ℂ) + T * I - 1).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg) := by
  have i1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 0)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  have i2 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 1)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  simp only [q69]
  rw [intervalIntegral.integral_add i1 i2,
    q13 (ρ := 0) (e := T) (by simp; linarith) (1 / 2) 2,
    q13 (ρ := 1) (e := T) (by simp; linarith) (1 / 2) 2]
  simp only [add_im, sub_im, log_im]

theorem q84 {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, q69 (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, q69 ((x : ℂ) + T * I)).im = π := by
  rw [q82, q83 hT]
  linarith [q81 hT]

theorem q85 {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, q68 (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, q68 ((x : ℂ) + T * I)).im =
      (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
        T / 2 * Real.log Real.pi := by
  have hpos : ∀ z ∈ q2 (1 / 2) 2 0 T, 0 < z.re := fun z hz => by
    have := hz.1.1
    linarith
  have hcont : ContinuousOn q68 (q1 (1 / 2) 2 0 T) := fun z hz =>
    (q73 (hpos z (q18 _ _ _ _ (by norm_num) hT.le hz))).continuousAt.continuousWithinAt
  have hBI := q5 (by norm_num) hT.le hcont
  have hC := q10 (F := q68) (a := 1 / 2) (b := 2) (c := 0) (d := T) (by norm_num) hT.le
    (fun z hz => (q73 (hpos z hz)).differentiableWithinAt)
  have him := congrArg Complex.im hC
  unfold q0 at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, q62 hBI.h1, q62 hBI.h2, q63 hBI.h3,
    q63 hBI.h4, zero_im] at him
  have e1 : ∀ x : ℝ, (q68 ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact q76 x
  simp only [e1, intervalIntegral.integral_zero] at him
  have e4 : ∀ y : ℝ, (q68 (((1 / 2 : ℝ) : ℂ) + y * I)).re =
      -Real.log π / 2 + (digamma (1 / 4 + y / 2 * I)).re / 2 := by
    intro y
    have ha : (((1 / 2 : ℝ) : ℂ) + y * I) / 2 = 1 / 4 + y / 2 * I := by push_cast; ring
    rw [q68, ha, add_re, div_ofNat_re, div_ofNat_re, neg_re, ofReal_re]
  simp only [e4] at him
  have hdi : IntervalIntegrable (fun y : ℝ => (digamma (1 / 4 + y / 2 * I)).re / 2) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine (Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun y => ?_)).div_const 2
    have hγ : ContinuousAt (fun y : ℝ => (1 / 4 : ℂ) + y / 2 * I) y := by fun_prop
    exact (q72 (by norm_num)).continuousAt.comp_of_eq hγ rfl
  rw [intervalIntegral.integral_add intervalIntegrable_const hdi, intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul] at him
  simp only [ofReal_ofNat] at *
  have hT2 : (T - 0) * (-Real.log π / 2) = -(T / 2 * Real.log π) := by ring
  rw [hT2] at him
  have hfin : (∫ x in (1 / 2 : ℝ)..2, (q68 ((x : ℂ) + T * I)).im) =
      (∫ x in (1 / 2 : ℝ)..2, q68 ((x : ℂ) + T * I)).im := (q62 hBI.h2).symm
  have hfin2 : (∫ y in (0 : ℝ)..T, (q68 (2 + y * I)).re) =
      (∫ y in (0 : ℝ)..T, q68 (2 + y * I)).re := by
    have := (q63 hBI.h3).symm
    simpa using this
  linarith

theorem q86 : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 := by
  intro T hT hzT
  have hmain := q67 hT hzT
  have hR2 : ∀ y : ℝ, 0 < (((2 : ℝ) : ℂ) + y * I).re ∧ (((2 : ℝ) : ℂ) + y * I) ≠ 1 ∧
      (((2 : ℝ) : ℂ) + y * I) ≠ 0 ∧ riemannZeta (((2 : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro y
    have hre : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
    refine ⟨by rw [hre]; norm_num, ?_, ?_,
      riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; norm_num)⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre, one_re] at this
      norm_num at this
    · intro h
      have := congrArg Complex.re h
      rw [hre, zero_re] at this
      norm_num at this
  have hTp : ∀ x ∈ Icc (1 / 2 : ℝ) 2, 0 < ((x : ℂ) + T * I).re ∧ ((x : ℂ) + T * I) ≠ 1 ∧
      ((x : ℂ) + T * I) ≠ 0 ∧ riemannZeta ((x : ℂ) + T * I) ≠ 0 := by
    intro x hx
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    refine ⟨by rw [hre]; linarith [hx.1], ?_, ?_, fun h => hzT _ h him⟩
    · intro h
      have := congrArg Complex.im h
      rw [him, one_im] at this
      linarith
    · intro h
      have := congrArg Complex.im h
      rw [him, zero_im] at this
      linarith
  have cR : Continuous fun y : ℝ => ((2 : ℝ) : ℂ) + y * I := by fun_prop
  have cT : Continuous fun x : ℝ => (x : ℂ) + T * I := by fun_prop
  have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  have iLR : IntervalIntegrable (fun y : ℝ => logDeriv q34 (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    q61 cR hT.le fun y _ =>
      q60 (q41 (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2)
  have iAR : IntervalIntegrable (fun y : ℝ => q69 (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    q61 cR hT.le fun y _ => q80 (hR2 y).2.2.1 (hR2 y).2.1
  have iGR : IntervalIntegrable (fun y : ℝ => q68 (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    q61 cR hT.le fun y _ => (q73 (hR2 y).1).continuousAt
  have iZR : IntervalIntegrable
      (fun y : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    q61 cR hT.le fun y _ => q79 (hR2 y).2.1 (hR2 y).2.2.2
  have iLT : IntervalIntegrable (fun x : ℝ => logDeriv q34 ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    q61 cT h12 fun x hx =>
      q60 (q41 (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2)
  have iAT : IntervalIntegrable (fun x : ℝ => q69 ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    q61 cT h12 fun x hx => q80 (hTp x hx).2.2.1 (hTp x hx).2.1
  have iGT : IntervalIntegrable (fun x : ℝ => q68 ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    q61 cT h12 fun x hx => (q73 (hTp x hx).1).continuousAt
  have iZT : IntervalIntegrable (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + T * I))
      volume (1 / 2) 2 :=
    q61 cT h12 fun x hx => q79 (hTp x hx).2.1 (hTp x hx).2.2.2
  have hRdec : ∫ y in (0 : ℝ)..T, logDeriv q34 (((2 : ℝ) : ℂ) + y * I) =
      (∫ y in (0 : ℝ)..T, q69 (((2 : ℝ) : ℂ) + y * I)) +
        (∫ y in (0 : ℝ)..T, q68 (((2 : ℝ) : ℂ) + y * I)) +
          ∫ y in (0 : ℝ)..T, logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_add iAR iGR,
      ← intervalIntegral.integral_add (iAR.add iGR) iZR]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact q78 (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2
  have hTdec : ∫ x in (1 / 2 : ℝ)..2, logDeriv q34 ((x : ℂ) + T * I) =
      (∫ x in (1 / 2 : ℝ)..2, q69 ((x : ℂ) + T * I)) +
        (∫ x in (1 / 2 : ℝ)..2, q68 ((x : ℂ) + T * I)) +
          ∫ x in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((x : ℂ) + T * I) := by
    rw [← intervalIntegral.integral_add iAT iGT,
      ← intervalIntegral.integral_add (iAT.add iGT) iZT]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h12] at hx
    exact q78 (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2
  rw [← q63 iLR, ← q62 iLT, hRdec, hTdec, add_re, add_re, add_im, add_im, q63 iZR,
    q62 iZT] at hmain
  have hA := q84 hT
  have hG := q85 hT
  simp only [ofReal_ofNat] at hmain hA hG
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  set X := (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
    T / 2 * Real.log Real.pi with hX
  set V := ∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re with hV
  set W := ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im with hW
  have key : π * N = X + π + (V - W) := by linarith
  have e : X / π + 1 + (V - W) / π = (X + π + (V - W)) / π := by
    rw [add_div, add_div, div_self hpi0]
  rw [e, eq_div_iff hpi0]
  linear_combination key

end OMA.P_arxiv_2509_07792_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H1.q86
