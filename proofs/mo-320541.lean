import OMAStatements.S_mo_320541

/-!
# Proof of OMA.S_mo_320541.main

We show that every admissible positive 1-periodic pair `(f, g)` with
`mass f + mass g = 1` has strictly positive total energy `energy f + energy g > 0`,
and then construct constant positive competitors `u ≡ √p`, `v ≡ √(1 - p)` whose
total energy `-(1/2) * (p * log p + (1 - p) * log (1 - p))` approaches `0` as `p → 0⁺`.

To prove `0 < energy f` whenever `mass f < 1`, write `a = ∫₀¹ f` and
`K = ∫₀¹ (f')²`. Then `0 < a² ≤ mass f < 1` gives `a ∈ (0, 1)` and `a² log a < 0`,
while periodicity and the mean-value point `f y = a` yield the uniform bound
`|f x - a| ≤ (1/2) * √K`. When `K ≥ 1`, `log (f x) ≤ (1/2) * √K` gives
`energy f > K / 2 > 0`; when `K < 1`, `f x < 3/2` and a quadratic Taylor upper bound
`t² log t ≤ a² log a + (2a log a + a)(t - a) + 2(t - a)²` on `(0, 3/2]` give
`energy f ≥ K / 2 - a² log a > 0`.
-/

open scoped ContDiff Interval
open MeasureTheory

namespace MO320541Proof

open OMA.S_mo_320541

private lemma mass_pos {f : ℝ → ℝ} (hf : PositivePeriodic f) : 0 < mass f := by
  dsimp [mass]
  exact intervalIntegral.integral_pos zero_lt_one
    (hf.1.continuous.pow 2).continuousOn
    (fun x _ => sq_nonneg (f x))
    ⟨0, ⟨le_rfl, zero_le_one⟩, sq_pos_of_pos (hf.2.2 0)⟩

private lemma mean_sq_le_sq_integral {h : ℝ → ℝ} (hcont : Continuous h) :
    (∫ x in (0 : ℝ)..1, h x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, h x ^ 2 := by
  let c : ℝ := ∫ x in (0 : ℝ)..1, h x
  have hint_h : IntervalIntegrable h volume 0 1 := hcont.intervalIntegrable 0 1
  have hint_h2 : IntervalIntegrable (fun x => h x ^ 2) volume 0 1 :=
    (hcont.pow 2).intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (h x - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hfun : (fun x => (h x - c) ^ 2) = (fun x => h x ^ 2 - 2 * c * h x + c ^ 2) := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_add (hint_h2.sub (hint_h.const_mul (2 * c)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hint_h2 (hint_h.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ x in (0 : ℝ)..1, h x ^ 2) - 2 * c * c + c ^ 2 at hnonneg
  change c ^ 2 ≤ ∫ x in (0 : ℝ)..1, h x ^ 2
  linarith

private lemma mean_sq_le_mass {f : ℝ → ℝ} (hf : PositivePeriodic f) :
    (∫ x in (0 : ℝ)..1, f x) ^ 2 ≤ mass f :=
  mean_sq_le_sq_integral hf.1.continuous

private lemma abs_integral_deriv_sq_le {f : ℝ → ℝ} (hf : PositivePeriodic f) :
    (∫ x in (0 : ℝ)..1, |deriv f x|) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (deriv f x) ^ 2 := by
  have h := mean_sq_le_sq_integral (hf.1.continuous_deriv (by simp)).abs
  simpa [sq_abs] using h

private lemma exists_mean_pt {f : ℝ → ℝ} (hf : PositivePeriodic f) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, f y = ∫ x in (0 : ℝ)..1, f x := by
  let a : ℝ := ∫ x in (0 : ℝ)..1, f x
  have hcont : Continuous f := hf.1.continuous
  have hle : ∃ y₁ ∈ Set.Icc (0 : ℝ) 1, f y₁ ≤ a := by
    by_contra h
    push Not at h
    have hpos : 0 < ∫ x in (0 : ℝ)..1, (f x - a) :=
      intervalIntegral.integral_pos zero_lt_one (hcont.sub continuous_const).continuousOn
        (fun x hx => sub_nonneg.mpr (le_of_lt (h x (Set.Ioc_subset_Icc_self hx))))
        ⟨0, ⟨le_rfl, zero_le_one⟩, sub_pos.mpr (h 0 ⟨le_rfl, zero_le_one⟩)⟩
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const] at hpos
    simp only [sub_zero, smul_eq_mul, one_mul] at hpos
    change 0 < a - a at hpos
    linarith
  have hge : ∃ y₂ ∈ Set.Icc (0 : ℝ) 1, a ≤ f y₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < ∫ x in (0 : ℝ)..1, (a - f x) :=
      intervalIntegral.integral_pos zero_lt_one (continuous_const.sub hcont).continuousOn
        (fun x hx => sub_nonneg.mpr (le_of_lt (h x (Set.Ioc_subset_Icc_self hx))))
        ⟨0, ⟨le_rfl, zero_le_one⟩, sub_pos.mpr (h 0 ⟨le_rfl, zero_le_one⟩)⟩
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1),
      intervalIntegral.integral_const] at hpos
    simp only [sub_zero, smul_eq_mul, one_mul] at hpos
    change 0 < a - a at hpos
    linarith
  rcases hle with ⟨y₁, hy₁, hfy₁⟩
  rcases hge with ⟨y₂, hy₂, hfy₂⟩
  rcases le_total y₁ y₂ with h12 | h21
  · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc h12 hcont.continuousOn ⟨hfy₁, hfy₂⟩
    exact ⟨y, ⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩, hy_eq⟩
  · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc' h21 hcont.continuousOn ⟨hfy₁, hfy₂⟩
    exact ⟨y, ⟨hy₂.1.trans hy.1, hy.2.trans hy₁.2⟩, hy_eq⟩

private lemma osc_bound {f : ℝ → ℝ} (hf : PositivePeriodic f) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f x - ∫ t in (0 : ℝ)..1, f t| ≤ (1 / 2) * Real.sqrt (∫ t in (0 : ℝ)..1, (deriv f t) ^ 2) := by
  let a : ℝ := ∫ t in (0 : ℝ)..1, f t
  let K : ℝ := ∫ t in (0 : ℝ)..1, (deriv f t) ^ 2
  have hcont_d : Continuous (deriv f) := hf.1.continuous_deriv (by simp)
  have hdiff : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hper_d : Function.Periodic (fun t => |deriv f t|) 1 := fun t => by
    have hd : deriv f (t + 1) = deriv f t := by
      rw [← deriv_comp_add_const f 1 t]
      have hfun : (fun s => f (s + 1)) = f := funext hf.2.1
      rw [hfun]
    dsimp only
    rw [hd]
  have hftc : ∀ u v : ℝ, u ≤ v → |f v - f u| ≤ ∫ t in u..v, |deriv f t| := by
    intro u v huv
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hdiff t).hasDerivAt) (hcont_d.intervalIntegrable u v)
    rw [← hsub]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  have hper_int : ∀ u : ℝ, (∫ t in u..(u + 1), |deriv f t|) = ∫ t in (0 : ℝ)..1, |deriv f t| := by
    intro u
    have h := hper_d.intervalIntegral_add_eq u 0
    rwa [zero_add] at h
  have hJ : (∫ t in (0 : ℝ)..1, |deriv f t|) ≤ Real.sqrt K :=
    Real.le_sqrt_of_sq_le (abs_integral_deriv_sq_le hf)
  obtain ⟨y, hy_mem, hy⟩ := exists_mean_pt hf
  intro x hx_mem
  change |f x - a| ≤ (1 / 2) * Real.sqrt K
  have hy' : f y = a := hy
  have h2 : 2 * |f x - a| ≤ Real.sqrt K := by
    rcases le_total x y with hxy | hyx
    · have h1 := hftc x y hxy
      have h2' := hftc y (x + 1) (by linarith [hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2])
      rw [hf.2.1 x, hy'] at h2'
      rw [hy', abs_sub_comm] at h1
      have hsum : (∫ t in x..y, |deriv f t|) + ∫ t in y..(x + 1), |deriv f t| =
          ∫ t in x..(x + 1), |deriv f t| :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.abs.intervalIntegrable x y) (hcont_d.abs.intervalIntegrable y (x + 1))
      rw [hper_int x] at hsum
      linarith [h1, h2', hsum, hJ]
    · have h1 := hftc y x hyx
      have h2' := hftc x (y + 1) (by linarith [hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2])
      rw [hf.2.1 y, hy'] at h2'
      rw [hy'] at h1
      rw [abs_sub_comm] at h2'
      have hsum : (∫ t in y..x, |deriv f t|) + ∫ t in x..(y + 1), |deriv f t| =
          ∫ t in y..(y + 1), |deriv f t| :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.abs.intervalIntegrable y x) (hcont_d.abs.intervalIntegrable x (y + 1))
      rw [hper_int y] at hsum
      linarith [h1, h2', hsum, hJ]
  linarith

private lemma taylor_upper_sq_mul_log {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht0 : 0 < t) (ht32 : t ≤ 3 / 2) :
    t ^ 2 * Real.log t ≤ a ^ 2 * Real.log a + (2 * a * Real.log a + a) * (t - a) +
      2 * (t - a) ^ 2 := by
  let g : ℝ → ℝ := fun s =>
    a ^ 2 * Real.log a + (2 * a * Real.log a + a) * (s - a) + 2 * (s - a) ^ 2 -
      s ^ 2 * Real.log s
  let g' : ℝ → ℝ := fun s =>
    (2 * a * Real.log a + a) + 4 * (s - a) - (2 * s * Real.log s + s)
  have hlog32 : 2 * Real.log (3 / 2 : ℝ) ≤ 1 := by
    have hexp : (3 / 2 : ℝ) ^ 2 ≤ Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have hsqrt : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have hsq : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [hexp]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_le_log (by norm_num) hsqrt
    rw [Real.log_exp] at hlog
    linarith
  have hg'_deriv : ∀ s ∈ Set.Ioc (0 : ℝ) (3 / 2), HasDerivAt g' (1 - 2 * Real.log s) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hd1 := ((hasDerivAt_id s).sub_const a).const_mul 4 |>.const_add (2 * a * Real.log a + a)
    have hd2 := (((hasDerivAt_id s).const_mul 2).mul (Real.hasDerivAt_log hs0)).add (hasDerivAt_id s)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp [hs0]
    ring
  have hg_deriv : ∀ s ∈ Set.Ioc (0 : ℝ) (3 / 2), HasDerivAt g (g' s) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hlin := ((hasDerivAt_id s).sub_const a).const_mul (2 * a * Real.log a + a) |>.const_add
      (a ^ 2 * Real.log a)
    have hsq := (((hasDerivAt_id s).sub_const a).pow 2).const_mul 2
    have hd2 := ((hasDerivAt_id s).pow 2).mul (Real.hasDerivAt_log hs0)
    refine ((hlin.add hsq).sub hd2).congr_deriv ?_
    dsimp [g']
    simp only [mul_one, pow_one]
    field_simp [hs0]
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioc (0 : ℝ) (3 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (3 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
          |>.continuousOn
      · exact ((continuous_const.mul continuous_id).continuousOn.mul (Real.continuousOn_log.mono
          fun _ hx => hx.1.ne')).add continuousOn_id
    · intro s hs
      exact (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg'_deriv s hs').deriv]
      have hls : Real.log s ≤ Real.log (3 / 2) := Real.log_le_log hs'.1 hs'.2
      linarith
  have hg'a : g' a = 0 := by
    dsimp [g']
    ring
  have hga : g a = 0 := by
    dsimp [g]
    ring
  have hg_nonneg : 0 ≤ g t := by
    rcases le_total a t with hat | hta
    · have hmono : MonotoneOn g (Set.Icc a (3 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a (3 / 2)) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ ?_
          · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
              |>.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
          · exact (continuousOn_id.pow 2).mul (Real.continuousOn_log.mono
              fun s hs => (ha0.trans_le hs.1).ne')
        · intro s hs
          have hs' : s ∈ Set.Ioc (0 : ℝ) (3 / 2) := ⟨ha0.trans_le (interior_subset hs).1,
            (interior_subset hs).2⟩
          exact (hg_deriv s hs').differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Ioc (0 : ℝ) (3 / 2) := ⟨ha0.trans_le (interior_subset hs).1,
            (interior_subset hs).2⟩
          rw [(hg_deriv s hs').deriv, ← hg'a]
          exact hg'_mono ⟨ha0, by linarith⟩ hs' (interior_subset hs).1
      rw [← hga]
      exact hmono ⟨le_rfl, by linarith⟩ ⟨hat, ht32⟩ hat
    · have hanti : AntitoneOn g (Set.Icc t a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t a) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ ?_
          · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
              |>.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
          · exact (continuousOn_id.pow 2).mul (Real.continuousOn_log.mono
              fun s hs => (ht0.trans_le hs.1).ne')
        · intro s hs
          have hs' : s ∈ Set.Ioc (0 : ℝ) (3 / 2) := ⟨ht0.trans_le (interior_subset hs).1,
            (interior_subset hs).2.trans (by linarith)⟩
          exact (hg_deriv s hs').differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Ioc (0 : ℝ) (3 / 2) := ⟨ht0.trans_le (interior_subset hs).1,
            (interior_subset hs).2.trans (by linarith)⟩
          rw [(hg_deriv s hs').deriv, ← hg'a]
          exact hg'_mono hs' ⟨ha0, by linarith⟩ (interior_subset hs).2
      rw [← hga]
      exact hanti ⟨le_rfl, hta⟩ ⟨hta, le_rfl⟩ hta
  dsimp [g] at hg_nonneg
  linarith

private lemma energy_pos_of_mass_lt_one {f : ℝ → ℝ} (hf : PositivePeriodic f)
    (hmass : mass f < 1) : 0 < energy f := by
  let a : ℝ := ∫ x in (0 : ℝ)..1, f x
  let K : ℝ := ∫ x in (0 : ℝ)..1, (deriv f x) ^ 2
  have hcont : Continuous f := hf.1.continuous
  have ha_pos : 0 < a := intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x _ => (hf.2.2 x).le) ⟨0, ⟨le_rfl, zero_le_one⟩, hf.2.2 0⟩
  have ha_sq : a ^ 2 ≤ mass f := mean_sq_le_mass hf
  have ha_lt : a < 1 := by nlinarith
  have hK_nonneg : 0 ≤ K :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hcont_log : Continuous (fun x => f x ^ 2 * Real.log (f x)) :=
    (hcont.pow 2).mul (Real.continuousOn_log.comp_continuous hcont fun x => (hf.2.2 x).ne')
  have hint_log : IntervalIntegrable (fun x => f x ^ 2 * Real.log (f x)) volume 0 1 :=
    hcont_log.intervalIntegrable 0 1
  rcases le_or_gt 1 K with hK1 | hK1
  · have hsqrt_le : Real.sqrt K ≤ K :=
      (Real.sqrt_le_iff (x := K) (y := K)).mpr ⟨hK_nonneg, by nlinarith⟩
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        f x ^ 2 * Real.log (f x) ≤ f x ^ 2 * ((1 / 2) * K) := by
      intro x hx
      have hosc := osc_bound hf x hx
      have hfx : f x ≤ 1 + (1 / 2) * Real.sqrt K := by
        linarith [(abs_le.mp hosc).2]
      have hlog1 : Real.log (f x) ≤ Real.log (1 + (1 / 2) * Real.sqrt K) :=
        Real.log_le_log (hf.2.2 x) hfx
      have hlog2 : Real.log (1 + (1 / 2) * Real.sqrt K) ≤ (1 / 2) * Real.sqrt K := by
        have hpos : 0 < 1 + (1 / 2) * Real.sqrt K := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hlog3 : Real.log (f x) ≤ (1 / 2) * K := by linarith
      exact mul_le_mul_of_nonneg_left hlog3 (sq_nonneg _)
    have hint_rhs : IntervalIntegrable (fun x => f x ^ 2 * ((1 / 2) * K)) volume 0 1 :=
      (hcont.pow 2).intervalIntegrable 0 1 |>.mul_const _
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_log hint_rhs hpt
    rw [intervalIntegral.integral_mul_const] at hmono
    change (∫ x in (0 : ℝ)..1, f x ^ 2 * Real.log (f x)) ≤ mass f * ((1 / 2) * K) at hmono
    have hmass_pos : 0 < mass f := mass_pos hf
    change 0 < K - ∫ x in (0 : ℝ)..1, f x ^ 2 * Real.log (f x)
    nlinarith
  · have hsqrt_lt : Real.sqrt K < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
      exact hK1
    let C1 : ℝ := a ^ 2 * Real.log a
    let C2 : ℝ := 2 * a * Real.log a + a
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        f x ^ 2 * Real.log (f x) ≤ C1 + C2 * (f x - a) + K / 2 := by
      intro x hx
      have hosc := osc_bound hf x hx
      have hfx32 : f x ≤ 3 / 2 := by
        linarith [(abs_le.mp hosc).2]
      have htaylor := taylor_upper_sq_mul_log ha_pos ha_lt (hf.2.2 x) hfx32
      have hsq : (f x - a) ^ 2 ≤ ((1 / 2) * Real.sqrt K) ^ 2 := by
        rw [← sq_abs (f x - a)]
        exact pow_le_pow_left₀ (abs_nonneg _) hosc 2
      rw [mul_pow, Real.sq_sqrt hK_nonneg] at hsq
      linarith
    have hint_lin : IntervalIntegrable (fun x => C1 + C2 * (f x - a) + K / 2) volume 0 1 :=
      (intervalIntegrable_const.add
        ((hcont.sub continuous_const).intervalIntegrable 0 1 |>.const_mul C2)).add
        intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_log hint_lin hpt
    have hsub : (∫ x in (0 : ℝ)..1, (f x - a)) = 0 := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [a]
    have hmul : (∫ x in (0 : ℝ)..1, C2 * (f x - a)) = 0 := by
      rw [intervalIntegral.integral_const_mul, hsub, mul_zero]
    have hlin_val : (∫ x in (0 : ℝ)..1, (C1 + C2 * (f x - a) + K / 2)) = C1 + K / 2 := by
      have hint0 : IntervalIntegrable (fun x => f x - a) volume 0 1 :=
        (hcont.intervalIntegrable 0 1).sub intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun x => C2 * (f x - a)) volume 0 1 :=
        hint0.const_mul C2
      have hint1 : IntervalIntegrable (fun x => C1 + C2 * (f x - a)) volume 0 1 :=
        intervalIntegrable_const.add hint2
      have ha1 : (∫ x in (0 : ℝ)..1, (C1 + C2 * (f x - a) + K / 2)) =
          (∫ x in (0 : ℝ)..1, (C1 + C2 * (f x - a))) + ∫ _ in (0 : ℝ)..1, K / 2 :=
        intervalIntegral.integral_add hint1 intervalIntegrable_const
      have ha2 : (∫ x in (0 : ℝ)..1, (C1 + C2 * (f x - a))) =
          (∫ _ in (0 : ℝ)..1, C1) + ∫ x in (0 : ℝ)..1, C2 * (f x - a) :=
        intervalIntegral.integral_add intervalIntegrable_const hint2
      rw [ha1, ha2, hmul, intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, one_mul]
      ring
    rw [hlin_val] at hmono
    have hlog_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt
    have hC1_neg : C1 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos ha_pos) hlog_neg
    change 0 < K - ∫ x in (0 : ℝ)..1, f x ^ 2 * Real.log (f x)
    linarith

theorem proof_main :
    ∀ f g : ℝ → ℝ, PositivePeriodic f → PositivePeriodic g →
      mass f + mass g = 1 →
        ∃ u v : ℝ → ℝ, PositivePeriodic u ∧ PositivePeriodic v ∧
          mass u + mass v = 1 ∧ energy u + energy v < energy f + energy g := by
  intro f g hf hg hfg
  have hmf : mass f < 1 := by linarith [mass_pos hg]
  have hmg : mass g < 1 := by linarith [mass_pos hf]
  have hE : 0 < energy f + energy g :=
    add_pos (energy_pos_of_mass_lt_one hf hmf) (energy_pos_of_mass_lt_one hg hmg)
  let Φ : ℝ → ℝ := fun p => -(1 / 2) * (p * Real.log p + (1 - p) * Real.log (1 - p))
  have hΦ_cont : Continuous Φ := by
    refine continuous_const.mul (Continuous.add Real.continuous_mul_log ?_)
    exact Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have htend := Metric.tendsto_nhds.mp (hΦ_cont.continuousAt (x := 0)).tendsto
    (energy f + energy g) hE
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp htend
  let p : ℝ := min (1 / 2) (δ / 2)
  have hp0 : 0 < p := lt_min (by norm_num) (by linarith)
  have hp1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpδ : dist p 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp0]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hΦp : Φ p < energy f + energy g := by
    have h := hball hpδ
    rw [hΦ0, Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).2
  let u : ℝ → ℝ := fun _ => Real.sqrt p
  let v : ℝ → ℝ := fun _ => Real.sqrt (1 - p)
  have hu : PositivePeriodic u :=
    ⟨contDiff_const, fun _ => rfl, fun _ => Real.sqrt_pos.mpr hp0⟩
  have hv : PositivePeriodic v :=
    ⟨contDiff_const, fun _ => rfl, fun _ => Real.sqrt_pos.mpr (by linarith)⟩
  have hmass_uv : mass u + mass v = 1 := by
    dsimp [mass, u, v]
    rw [Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith)]
    simp [intervalIntegral.integral_const]
  have henergy_const : ∀ {c : ℝ} (hc : 0 < c),
      energy (fun _ : ℝ => Real.sqrt c) = -(1 / 2) * (c * Real.log c) := by
    intro c hc
    dsimp [energy]
    simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, zero_sub, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul, Real.sq_sqrt hc.le, Real.log_sqrt hc.le]
    ring
  refine ⟨u, v, hu, hv, hmass_uv, ?_⟩
  change energy (fun _ => Real.sqrt p) + energy (fun _ => Real.sqrt (1 - p)) <
    energy f + energy g
  rw [henergy_const hp0, henergy_const (by linarith)]
  have heq : -(1 / 2) * (p * Real.log p) + -(1 / 2) * ((1 - p) * Real.log (1 - p)) = Φ p := by
    dsimp [Φ]; ring
  rw [heq]
  exact hΦp

end MO320541Proof

theorem OMA.solution : type_of% @OMA.S_mo_320541.main := MO320541Proof.proof_main
