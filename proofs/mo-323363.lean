import OMAStatements.S_mo_323363

open Real Set Filter Function
open scoped ContDiff Topology

namespace OMA.S_mo_323363

section

-- The two fiber pairs are driven half a period apart. We localize the
-- partition of unity to regions where the appropriate local clock is affine.
theorem T_pos : 0 < T := by
  apply log_pos
  linarith [sqrt_nonneg 2]

noncomputable def wrap (s : ℝ) := toIcoMod T_pos (-(T/2)) s

theorem wrap_mem (s : ℝ) : -(T/2) ≤ wrap s ∧ wrap s < T/2 := by
  have h := toIcoMod_mem_Ico T_pos (-(T/2)) s
  exact ⟨h.1, lt_of_lt_of_eq h.2 (by ring)⟩

theorem wrap_id {s : ℝ} (h : -(T/2) ≤ s) (k : s < T/2) : wrap s = s :=
  (toIcoMod_eq_self T_pos).mpr ⟨h, by linarith⟩

theorem wrap_per : Periodic wrap T := fun _ => toIcoMod_add_right _ _ _

theorem wrap_shift (s t : ℝ) : wrap (wrap s + t) = wrap (s+t) := by
  have he : wrap s + t = s+t - toIcoDiv T_pos (-(T/2)) s • T := by
    unfold wrap toIcoMod
    abel
  rw [he]
  exact toIcoMod_sub_zsmul _ _ _ _

theorem wrap_half (s : ℝ) : |wrap (s-T/2)| = T/2 - |wrap s| := by
  rw [sub_eq_add_neg, ← wrap_shift, ← sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := wrap_mem s
  rcases le_or_gt 0 (wrap s) with h | h
  · rw [wrap_id (by linarith) (by linarith [T_pos]),
      abs_of_nonpos (by linarith : wrap s-T/2 ≤ 0), abs_of_nonneg h]
    ring
  · rw [← wrap_per (wrap s-T/2), wrap_id (by linarith [T_pos]) (by linarith),
      abs_of_nonneg (by linarith : 0 ≤ wrap s-T/2+T), abs_of_neg h]
    ring

theorem wrap_local {s : ℝ} (h : |wrap s| < T/2) :
    wrap =ᶠ[𝓝 s] fun t => wrap s + (t-s) := by
  have hc : ContinuousAt (fun t => wrap s + (t-s)) s := by fun_prop
  have hm : wrap s + (s-s) ∈ Ioo (-(T/2)) (T/2) := by simpa using abs_lt.mp h
  filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hm)] with t ht
  have e := wrap_shift s (t-s)
  rw [add_sub_cancel] at e
  exact e.symm.trans (wrap_id ht.1.le ht.2)

end

section

theorem wrap_diff {s : ℝ} (h : |wrap s| < T/2) : ContDiffAt ℝ ∞ wrap s :=
  (show ContDiffAt ℝ ∞ (fun t => wrap s + (t-s)) s by fun_prop).congr_of_eventuallyEq
    (wrap_local h)

theorem wrap_abs_cont : Continuous fun s => |wrap s| := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  by_cases he : |wrap s| < T/2
  · exact (wrap_diff he).continuousAt.abs
  · have hhalf (t : ℝ) : |wrap t| = T/2 - |wrap (t+T/2)| := by
      simpa using wrap_half (t+T/2)
    have h : |wrap (s+T/2)| < T/2 := by linarith [hhalf s,T_pos]
    have hc : ContinuousAt (fun t => wrap (t+T/2)) s :=
      (wrap_diff h).continuousAt.comp (f := fun t => t+T/2) (by fun_prop)
    exact (continuousAt_const.sub hc.abs).congr (Eventually.of_forall fun t => (hhalf t).symm)

theorem wrap_comp {f : Curve} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : r < T/2) (hzero : ∀ s, r < |s| → f s = 0) :
    ContDiff ℝ ∞ (fun s => f (wrap s)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases he : |wrap s| < T/2
  · exact hf.contDiffAt.comp s (wrap_diff he)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [wrap_abs_cont.continuousAt.eventually (lt_mem_nhds
      (lt_of_lt_of_le hr (le_of_not_gt he)))] with t ht
    exact hzero _ ht

theorem periodic_deriv {f : Curve} (hf : Periodic f T) (hs : ContDiff ℝ ∞ f) :
    Periodic (deriv f) T := by
  intro s
  have hd := (hs.differentiable (by simp) (s+T)).hasDerivAt
  have hc := hd.comp s ((hasDerivAt_id' s).add_const T)
  rw [mul_one] at hc
  exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun t => (hf t).symm)).deriv.symm

end

section

noncomputable def patch : ContDiffBump (0:ℝ) :=
  ⟨T/5, 3*T/10, by linarith [T_pos], by linarith [T_pos]⟩

noncomputable def belt : ContDiffBump (0:ℝ) :=
  ⟨7*T/20, 2*T/5, by linarith [T_pos], by linarith [T_pos]⟩

noncomputable def w (s : ℝ) := patch (wrap s)

noncomputable def localTime (s : ℝ) := wrap s * belt (wrap s)

theorem w_smooth : ContDiff ℝ ∞ w :=
  wrap_comp patch.contDiff (r := patch.rOut) (by
    change 3*T/10 < T/2
    linarith [T_pos]) fun s hs => patch.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact hs.le)

theorem localTime_smooth : ContDiff ℝ ∞ localTime :=
  wrap_comp (show ContDiff ℝ ∞ (fun s : ℝ => s * belt s) from contDiff_id.mul belt.contDiff)
    (r := belt.rOut) (by
      change 2*T/5 < T/2
      linarith [T_pos]) fun s hs => mul_eq_zero_of_right _ (belt.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero]; exact hs.le))

theorem localTime_local {s : ℝ} (h : |wrap s| < 7*T/20) :
    localTime =ᶠ[𝓝 s] fun t => wrap s + (t-s) := by
  apply EventuallyEq.trans _ (wrap_local (by linarith [T_pos] : |wrap s| < T/2))
  filter_upwards [wrap_abs_cont.continuousAt.eventually (gt_mem_nhds h)] with t ht
  have he : wrap t ∈ Metric.closedBall (0:ℝ) belt.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (show |wrap t| < 7*T/20 from ht).le
  simp [localTime, belt.one_of_mem_closedBall he]

theorem w_one {s : ℝ} (h : |wrap s| ≤ T/5) : w s = 1 :=
  patch.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact h)

theorem w_zero {s : ℝ} (h : 3*T/10 ≤ |wrap s|) : w s = 0 :=
  patch.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact h)

theorem w_per : Periodic w T := fun s => congrArg patch (wrap_per s)
theorem localTime_per : Periodic localTime T := fun s => by simp [localTime, wrap_per s]

end

section

def Cell (c : ℝ) (g : Curve) :=
  ContDiff ℝ ∞ g ∧ Periodic g T ∧
  (∀ s, 3*T/10 < |wrap (s-c)| → g s = 0) ∧
  ∀ s, |wrap (s-c)| < T/5 → g s = 1

noncomputable def other (s : ℝ) := 1-w s

theorem first_cell : Cell 0 w := by
  refine ⟨w_smooth,w_per,fun s hs => w_zero ?_,fun s hs => w_one ?_⟩
  · simpa using hs.le
  · simpa using hs.le

theorem second_cell : Cell (T/2) other := by
  refine ⟨contDiff_const.sub w_smooth, fun s => by simp [other, w_per s], ?_, ?_⟩
  · intro s hs
    rw [wrap_half] at hs
    rw [other, w_one (by linarith), sub_self]
  · intro s hs
    rw [wrap_half] at hs
    rw [other, w_zero (by linarith), sub_zero]

/- Put u = amp, v = track, r = rate and f = pulse. The prescribed curves
are P = exp(3s) u(s), y = exp(−2s) v(s), z = exp(s). Their differential
equations require r = v'−2v and f = u'+3u. Arrange that f is supported
where v and r vanish. Set uv = −g/2 for the corresponding weight g.
Then ur = (uv)' + uv = −(g'+g)/2. Summing this identity for the two
weights gives the cancellation of the large terms in the Hamiltonian. -/
noncomputable def amp (c s : ℝ) := exp (-3 * localTime (s-c))
noncomputable def pulse (c s : ℝ) := deriv (amp c) s + 3*amp c s
noncomputable def track (c : ℝ) (g : Curve) (s : ℝ) := -g s / (2 * amp c s)
noncomputable def rate (c : ℝ) (g : Curve) (s : ℝ) :=
  deriv (track c g) s - 2 * track c g s

theorem amp_pos (c s : ℝ) : 0 < amp c s := exp_pos _

theorem amp_per (c : ℝ) : Periodic (amp c) T := by
  intro s
  rw [amp, amp, add_sub_right_comm, localTime_per (s-c)]

theorem amp_smooth (c : ℝ) : ContDiff ℝ ∞ (amp c) :=
  (contDiff_const.mul (localTime_smooth.comp (contDiff_id.sub contDiff_const))).exp

theorem pulse_smooth (c : ℝ) : ContDiff ℝ ∞ (pulse c) :=
  (contDiff_infty_iff_deriv.mp (amp_smooth c)).2.add (contDiff_const.mul (amp_smooth c))

theorem pulse_per (c : ℝ) : Periodic (pulse c) T := by
  intro s
  simp only [pulse, periodic_deriv (amp_per c) (amp_smooth c) s, amp_per c s]

end

section

variable {c : ℝ} {g : Curve}

theorem pulse_zero {s : ℝ} (h : |wrap (s-c)| < 7*T/20) : pulse c s = 0 := by
  have hl : HasDerivAt localTime 1 (s-c) :=
    (((hasDerivAt_id' (s-c)).sub_const (s-c)).const_add (wrap (s-c))).congr_of_eventuallyEq
      (localTime_local h)
  have hd := ((hl.comp s ((hasDerivAt_id' s).sub_const c)).const_mul (-3)).exp
  have hda : HasDerivAt (amp c) (amp c s * (-3)) s := by
    rw [mul_one, mul_one] at hd
    exact hd
  rw [pulse, hda.deriv]
  ring

theorem offset_cont (c : ℝ) : Continuous fun s => |wrap (s-c)| :=
  wrap_abs_cont.comp (continuous_id.sub continuous_const)

theorem pulse_off {s : ℝ} (h : |wrap (s-c)| < 7*T/20) :
    pulse c =ᶠ[𝓝 s] fun _ => 0 := by
  filter_upwards [(offset_cont c).continuousAt.eventually (gt_mem_nhds h)] with t ht
  exact pulse_zero ht

theorem Cell.track_smooth (hg : Cell c g) : ContDiff ℝ ∞ (track c g) :=
  hg.1.neg.div (contDiff_const.mul (amp_smooth c)) fun s =>
    (mul_pos (by norm_num) (amp_pos c s)).ne'

theorem Cell.track_per (hg : Cell c g) : Periodic (track c g) T := by
  intro s
  simp only [track, amp_per c s, hg.2.1 s]

theorem Cell.rate_smooth (hg : Cell c g) : ContDiff ℝ ∞ (rate c g) :=
  (contDiff_infty_iff_deriv.mp hg.track_smooth).2.sub (contDiff_const.mul hg.track_smooth)

theorem Cell.rate_per (hg : Cell c g) : Periodic (rate c g) T := by
  intro s
  simp only [rate, periodic_deriv hg.track_per hg.track_smooth s, hg.track_per s]

theorem Cell.outside (hg : Cell c g) {s : ℝ} (he : 3*T/10 < |wrap (s-c)|) :
    track c g s = 0 ∧ rate c g s = 0 := by
  have h : track c g =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(offset_cont c).continuousAt.eventually (lt_mem_nhds he)] with t ht
    simp [track, hg.2.2.1 _ ht]
  exact ⟨h.eq_of_nhds, by simp [rate, h.deriv_eq, h.eq_of_nhds]⟩

end

section

variable {c : ℝ} {g : Curve}

theorem d_smooth (hg : ContDiff ℝ ∞ g) (s : ℝ) : HasDerivAt g (deriv g s) s :=
  (hg.differentiable (by simp) s).hasDerivAt

theorem Cell.disjoint (hg : Cell c g) (s : ℝ) :
    pulse c s * track c g s = 0 ∧ pulse c s * rate c g s = 0 := by
  by_cases he : 3*T/10 < |wrap (s-c)|
  · simp [(hg.outside he).1, (hg.outside he).2]
  · simp [pulse_zero (by linarith [T_pos] : |wrap (s-c)| < 7*T/20)]

theorem track_amp (c : ℝ) (g : Curve) (s : ℝ) :
    track c g s * amp c s = -g s / 2 := by
  unfold track
  have ha := (amp_pos c s).ne'
  field_simp

theorem Cell.transfer (hg : Cell c g) (s : ℝ) :
    rate c g s * amp c s = -(deriv g s + g s)/2 := by
  have hd := (d_smooth hg.track_smooth s).mul (d_smooth (amp_smooth c) s)
  have hd' : HasDerivAt (fun u => track c g u * amp c u) (-deriv g s / 2) s := by
    simp only [track_amp]
    exact (d_smooth hg.1 s).neg.div_const _
  have h₁ := hd.unique hd'
  have h₂ := (hg.disjoint s).1
  unfold pulse at h₂
  unfold rate
  linear_combination h₁ - h₂ + track_amp c g s

theorem Cell.center (hg : Cell c g) :
    track c g c < 0 ∧ rate c g c < 0 := by
  have h₀ : |wrap (c-c)| < T/5 := by
    rw [sub_self, wrap_id (by linarith [T_pos]) (by linarith [T_pos]), abs_zero]
    linarith [T_pos]
  have he : g =ᶠ[𝓝 c] fun _ => 1 := by
    filter_upwards [(offset_cont c).continuousAt.eventually (gt_mem_nhds h₀)] with t ht
    exact hg.2.2.2 t ht
  constructor
  · apply neg_of_mul_neg_left _ (amp_pos c c).le
    rw [track_amp, he.eq_of_nhds]
    norm_num
  · apply neg_of_mul_neg_left _ (amp_pos c c).le
    rw [hg.transfer, he.deriv_eq, he.eq_of_nhds]
    norm_num

end

section

noncomputable def a := rate 0 w
noncomputable def b := rate (T/2) other

theorem weighted (s : ℝ) :
    a s * amp 0 s + b s * amp (T/2) s = -(1:ℝ)/2 := by
  have hd : HasDerivAt other (-deriv w s) s := (d_smooth w_smooth s).const_sub _
  rw [a,b, first_cell.transfer, second_cell.transfer, hd.deriv, other]
  ring

theorem weighted_deriv (s : ℝ) :
    deriv a s * amp 0 s + deriv b s * amp (T/2) s = -(3:ℝ)/2 := by
  have ha : ContDiff ℝ ∞ a := first_cell.rate_smooth
  have hb : ContDiff ℝ ∞ b := second_cell.rate_smooth
  have hd := ((d_smooth ha s).mul (d_smooth (amp_smooth 0) s)).add
    ((d_smooth hb s).mul (d_smooth (amp_smooth (T/2)) s))
  have h0 : HasDerivAt (fun r => a r * amp 0 r + b r * amp (T/2) r) 0 s := by
    simp only [weighted]
    exact hasDerivAt_const _ _
  have he := hd.unique h0
  have h₁ : pulse 0 s * a s = 0 := (first_cell.disjoint s).2
  have h₂ : pulse (T/2) s * b s = 0 := (second_cell.disjoint s).2
  unfold pulse at h₁ h₂
  linear_combination he - h₁ - h₂ + 3 * weighted s

theorem regular : Regular a b := by
  refine ⟨first_cell.rate_smooth,second_cell.rate_smooth,
    first_cell.rate_per,second_cell.rate_per,fun s => ?_⟩
  by_contra! he
  have ha : a s = 0 := by nlinarith [sq_nonneg (a s), sq_nonneg (b s)]
  have hb : b s = 0 := by nlinarith [sq_nonneg (a s), sq_nonneg (b s)]
  have e := weighted s
  rw [ha,hb] at e
  norm_num at e

theorem at_first : track (T/2) other 0 = 0 ∧ b 0 = 0 := by
  apply second_cell.outside
  rw [wrap_half, wrap_id (by linarith [T_pos]) (by linarith [T_pos]), abs_zero]
  linarith [T_pos]

theorem at_second : track 0 w (T/2) = 0 ∧ a (T/2) = 0 := by
  apply first_cell.outside
  rw [sub_zero, ← wrap_per.sub_eq (T/2), show T/2-T = -(T/2) by ring,
      wrap_id le_rfl (by linarith [T_pos]), abs_neg, abs_of_pos (by linarith [T_pos] : 0 < T/2)]
  linarith [T_pos]

end

section

theorem periodic_min {f : Curve} (hf : Continuous f) (hp : Periodic f T) :
    ∃ s, ∀ t, f s ≤ f t := by
  have hc : IsCompact (range f) := hp.image_Icc T_pos 0 ▸ isCompact_Icc.image hf
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hc.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  exact ⟨s, fun t => hs (mem_range_self t)⟩

/- A fixed linear combination of the two rates has a positive value
unless both coefficients vanish. For negative coefficients evaluate on
a coordinate axis. Otherwise minimize the same combination of tracks
on the circle. Its minimum is negative and the derivative there vanishes. -/
theorem axes_positive (C D : ℝ) (hne : C ≠ 0 ∨ D ≠ 0) :
    ∃ s, 0 < C*a s + D*b s := by
  by_cases hc : C < 0
  · refine ⟨0, ?_⟩
    rw [at_first.2, mul_zero, add_zero]
    exact mul_pos_of_neg_of_neg hc first_cell.center.2
  by_cases hd : D < 0
  · refine ⟨T/2, ?_⟩
    rw [at_second.2, mul_zero, zero_add]
    exact mul_pos_of_neg_of_neg hd second_cell.center.2
  let f (s : ℝ) := C*track 0 w s + D*track (T/2) other s
  have hsm : ContDiff ℝ ∞ f :=
    (contDiff_const.mul first_cell.track_smooth).add (contDiff_const.mul second_cell.track_smooth)
  have hp : Periodic f T := fun s => by
    simp only [f,first_cell.track_per s,second_cell.track_per s]
  obtain ⟨s, hs⟩ := periodic_min hsm.continuous hp
  have hneg : f s < 0 := by
    rcases hne with h | h
    · refine (hs 0).trans_lt ?_
      unfold f
      rw [at_first.1, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.mp hc) (Ne.symm h)) first_cell.center.1
    · refine (hs (T/2)).trans_lt ?_
      unfold f
      rw [at_second.1, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.mp hd) (Ne.symm h)) second_cell.center.1
  have hmin : IsLocalMin f s := Eventually.of_forall hs
  have he := ((d_smooth first_cell.track_smooth s).const_mul C).add
    ((d_smooth second_cell.track_smooth s).const_mul D)
  have hz := (d_smooth hsm s).unique he
  rw [hmin.deriv_eq_zero] at hz
  refine ⟨s, ?_⟩
  unfold a b rate
  unfold f at hneg
  linarith

end

section

/- At the negative end of the cover, positive values repeated with
period T provide arbitrarily high barriers. On the accessible side of
one such barrier the effective potential has a uniform lower bound. -/
def Confined (U : Curve) :=
  ∀ E s₀ : ℝ, ∃ m : ℝ, ∀ x : ℝ, (∀ y ∈ Icc x s₀, U y ≤ E) → m ≤ U x

theorem energy_barrier {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Confined (V a b A B C D) := by
  intro E s₀
  let f : Curve := fun s => C*a s + D*b s
  have hf : Continuous f := (continuous_const.mul regular.1.continuous).add
    (continuous_const.mul regular.2.1.continuous)
  have hp : Periodic f T := fun s => by simp only [f, regular.2.2.1 s, regular.2.2.2.1 s]
  have hlo (s : ℝ) : exp (-s) * f s ≤ V a b A B C D s := by
    unfold V
    exact le_add_of_nonneg_left (by positivity)
  by_cases hne : C ≠ 0 ∨ D ≠ 0
  · obtain ⟨s,hs⟩ := axes_positive C D hne
    change 0 < f s at hs
    let u := min s₀ (-(E/f s))
    have hm : f s ∈ f '' Icc (u-T) (u-T+T) := by
      rw [hp.image_Icc T_pos]
      exact mem_range_self s
    obtain ⟨y,hy,he⟩ := hm
    have hy₀ : y ≤ u := by linarith [hy.2]
    have hy₁ := hy₀.trans (min_le_left _ _ : u ≤ s₀)
    have hy₂ := hy₀.trans (min_le_right _ _ : u ≤ -(E/f s))
    have hyE : E < V a b A B C D y := by
      apply lt_of_lt_of_le _ (hlo y)
      rw [he, ← div_lt_iff₀ hs]
      linarith [add_one_le_exp (-y)]
    obtain ⟨w₀,hw₀⟩ := periodic_min hf hp
    refine ⟨exp (-y) * min (f w₀) 0, fun x hx => ?_⟩
    have hxy : y ≤ x := le_of_not_ge fun h => hyE.not_ge (hx y ⟨h,hy₁⟩)
    exact (mul_le_mul_of_nonpos_right (exp_le_exp.mpr (neg_le_neg hxy))
      (min_le_right (f w₀) 0)).trans ((mul_le_mul_of_nonneg_left
        ((min_le_left (f w₀) 0).trans (hw₀ x)) (exp_pos _).le).trans (hlo x))
  · push Not at hne
    refine ⟨0, fun x _ => ?_⟩
    simpa [f, hne.1, hne.2] using hlo x

theorem V_smooth (A B C D : ℝ) : ContDiff ℝ ∞ (V a b A B C D) := by
  have ha := regular.1
  have hb := regular.2.1
  unfold V
  fun_prop

end

section

-- Establish the necessary global existence result directly from
-- Picard–Lindelöf and an a priori bound on each finite interval.
abbrev Plane := ℝ × ℝ

def Runs (F : Plane → Plane) (x : Plane) (q : ℝ → Plane) (r : ℝ) :=
  q 0 = x ∧ ∀ t ∈ Icc 0 r, HasDerivAt q (F (q t)) t

theorem Runs.mono {F : Plane → Plane} {x : Plane} {q : ℝ → Plane} {r s : ℝ}
    (h : Runs F x q s) (hu : r ≤ s) : Runs F x q r :=
  ⟨h.1, fun t ht => h.2 t ⟨ht.1, ht.2.trans hu⟩⟩

theorem uniform_local {F : Plane → Plane} (hF : ContDiff ℝ 1 F) {K : Set Plane}
    (hK : IsCompact K) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, ∃ q, Runs F x q δ := by
  refine hK.induction_on (p := fun S => ∃ δ > (0:ℝ), ∀ x ∈ S, ∃ q, Runs F x q δ)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨δ,hδ,h⟩
    exact ⟨δ,hδ,fun x hx => h x (hst hx)⟩
  · rintro s t ⟨d,hd,hs⟩ ⟨e,he,ht⟩
    refine ⟨min d e,lt_min hd he,fun x hx => ?_⟩
    rcases hx with h | h
    · obtain ⟨q,hq⟩ := hs x h
      exact ⟨q,hq.mono (min_le_left _ _)⟩
    · obtain ⟨q,hq⟩ := ht x h
      exact ⟨q,hq.mono (min_le_right _ _)⟩
  · intro x _
    obtain ⟨r,hr,ε,hε,h⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
      ε/2, half_pos hε, ?_⟩
    intro z hz
    obtain ⟨q,hq₀,hq⟩ := h z hz
    exact ⟨q,hq₀,fun t ht => hq t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

end

section

variable {F : Plane → Plane} {x : Plane}

theorem Runs.glue {q v : ℝ → Plane} {r s : ℝ} (h : Runs F x q r)
    (k : Runs F (q r) v s) (hr : 0 ≤ r) (_hs : 0 ≤ s) :
    ∃ p, Runs F x p (r+s) := by
  let p (t : ℝ) := if t ≤ r then q t else v (t-r)
  have hl (t : ℝ) (ht : t ≤ r) : p t = q t := if_pos ht
  have hu (t : ℝ) (ht : r ≤ t) : p t = v (t-r) := by
    rcases ht.eq_or_lt with h' | h'
    · subst t
      rw [hl _ le_rfl, sub_self, k.1]
    · exact if_neg h'.not_ge
  have hu' (t : ℝ) (ht : r ≤ t) (ht' : t ≤ r+s) :
      HasDerivAt (fun u => v (u-r)) (F (p t)) t := by
    rw [hu t ht]
    exact (k.2 (t-r) ⟨sub_nonneg.mpr ht,by linarith⟩).comp_sub_const t r
  refine ⟨p,(hl 0 hr).trans h.1,fun t ht => ?_⟩
  rcases lt_trichotomy t r with h' | rfl | h'
  · rw [hl t h'.le]
    exact (h.2 t ⟨ht.1,h'.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds h').mono fun u he => hl u he.le)
  · have h₁ : HasDerivWithinAt p (F (p t)) (Iic t) t := by
      rw [hl t le_rfl]
      exact (h.2 t ⟨hr,le_rfl⟩).hasDerivWithinAt.congr hl (hl t le_rfl)
    have h₂ := (hu' t le_rfl ht.2).hasDerivWithinAt (s := Ici t)
    exact (h₁.union (h₂.congr hu (hu t le_rfl))).hasDerivAt (by simp)
  · exact (hu' t h'.le ht.2).congr_of_eventuallyEq
      ((lt_mem_nhds h').mono fun u he => hu u he.le)

end

section

theorem continue_ode {F : Plane → Plane} (hF : ContDiff ℝ 1 F)
    (x : Plane) {L : ℝ} (hL : 0 < L) {M : ℝ}
    (hbound : ∀ r ∈ Icc 0 L, ∀ q, Runs F x q r → ‖q r‖ ≤ M) :
    ∃ q, Runs F x q L := by
  obtain ⟨d,hd,h⟩ := uniform_local hF (isCompact_closedBall 0 M)
  obtain ⟨q,hq,hq₁⟩ :=
    (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  obtain ⟨e,he,hq₂⟩ := hq₁
  have h₀ : Runs F x q 0 := by
    refine ⟨hq, fun t ht => hq₂ t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have many (n : ℕ) : ∃ p, Runs F x p (min (n*d) L) := by
    induction n with
    | zero => exact ⟨q,h₀.mono ((min_le_left _ _).trans (by simp))⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      have hh : min (n*d) L ∈ Icc 0 L :=
        ⟨le_min (by positivity) hL.le, min_le_right _ _⟩
      obtain ⟨v,hv⟩ := h _ (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact hbound _ hh p hp))
      obtain ⟨w,hw⟩ := hp.glue hv hh.1 hd.le
      refine ⟨w,hw.mono ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total (n*d) L with k | k
      · rw [min_eq_left k]
        exact min_le_left _ _
      · rw [min_eq_right k]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (L/d)
  simpa [min_eq_right (le_of_lt ((div_lt_iff₀ hd).mp hn))] using many n

end

section

noncomputable def forceField (U : Curve) (x : Plane) : Plane := (x.2, -deriv U x.1)
noncomputable def energy (U : Curve) (x : Plane) := x.2^2/2 + U x.1

variable {U : Curve} {q : ℝ → Plane} {x : Plane} {r : ℝ}

theorem Runs.first (hq : Runs (forceField U) x q r) {t : ℝ} (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).1) (q t).2 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht)

theorem Runs.second (hq : Runs (forceField U) x q r) {t : ℝ} (ht : t ∈ Icc 0 r) :
    HasDerivAt (fun s => (q s).2) (-deriv U (q t).1) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq.2 t ht)

theorem Runs.conserved (hq : Runs (forceField U) x q r) (hU : ContDiff ℝ ∞ U)
    {t : ℝ} (ht : t ∈ Icc 0 r) : energy U (q t) = energy U x := by
  have hd : ∀ s ∈ Icc 0 r, HasDerivAt (fun u => energy U (q u)) 0 s := by
    intro s hs
    have e := (((hq.second hs).pow 2).div_const 2).add
      ((d_smooth hU _).comp s (hq.first hs))
    convert e using 1
    all_goals first | rfl | (push_cast; ring)
  have hn := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun s hs => (hd s hs).hasDerivWithinAt)
    (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simp [hq.1, sub_eq_zero] at hn
  exact hn

end

section

variable {U : Curve} {q : ℝ → Plane} {x : Plane} {r : ℝ}

theorem Runs.speed_bound (hq : Runs (forceField U) x q r) (hU : ContDiff ℝ ∞ U)
    {m : ℝ} (hm : ∀ u : ℝ, (∀ y ∈ Icc u x.1, U y ≤ energy U x) → m ≤ U u)
    {t : ℝ} (ht : t ∈ Icc 0 r) : ‖(q t).2‖ ≤ √(2 * (energy U x - m)) := by
  have hs : ContinuousOn (fun u => (q u).1) (Icc 0 r) :=
    fun u hu => (hq.first hu).continuousAt.continuousWithinAt
  have h₁ : m ≤ U (q t).1 := by
    apply hm
    intro y hy
    have h₀ : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl, ht.1.trans ht.2⟩
    obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value ht h₀ hs
      (show y ∈ Icc (q t).1 (q 0).1 by rwa [hq.1])
    rw [← he, ← hq.conserved hU hu]
    exact le_add_of_nonneg_left (by positivity)
  have e := hq.conserved hU ht
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold energy at *
  linarith

theorem complete : Complete a b := by
  intro A B C D hA hB s₀ z₀ L hL
  let U := V a b A B C D
  let x : Plane := (s₀,z₀)
  have hs : ContDiff ℝ ∞ U := V_smooth _ _ _ _
  have hds := (contDiff_infty_iff_deriv.mp hs).2
  have hf : ContDiff ℝ 1 (forceField U) :=
    (contDiff_snd.prodMk (hds.neg.comp contDiff_fst)).of_le (by simp)
  obtain ⟨m,hm⟩ := energy_barrier (C := C) (D := D) hA hB (energy U x) x.1
  let N := √(2 * (energy U x - m))
  have hbound : ∀ r ∈ Icc 0 L, ∀ q, Runs (forceField U) x q r →
      ‖q r‖ ≤ max (‖x.1‖ + N*L) N := by
    intro r hr q hq
    have h₀ := left_mem_Icc.mpr hr.1
    have hr' := right_mem_Icc.mpr hr.1
    have hspeed : ∀ t ∈ Icc 0 r, ‖(q t).2‖ ≤ N := fun _ ht => hq.speed_bound hs hm ht
    have hd := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => (q t).2) (fun _ ht => (hq.first ht).hasDerivWithinAt) hspeed h₀ hr'
    rw [hq.1, sub_zero, Real.norm_of_nonneg hr.1] at hd
    rw [Prod.norm_def]
    apply max_le_max _ (hspeed r hr')
    have hm' := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ N by positivity)
    linarith [norm_le_norm_sub_add (q r).1 x.1]
  obtain ⟨q,hq⟩ := continue_ode hf x hL hbound
  exact ⟨fun t => (q t).1, fun t => (q t).2, congrArg Prod.fst hq.1,
    congrArg Prod.snd hq.1, fun _ ht => ⟨hq.first ht,hq.second ht⟩⟩

end

section

def Lattice (y q : ℝ) := ∃ m n : ℤ, y = m+n*√2 ∧ q = m-n*√2

theorem exp_T : exp T = 3+2*√2 := exp_log (by positivity)

theorem exp_negT : exp (-T) = 3-2*√2 := by
  rw [exp_neg, exp_T]
  apply inv_eq_of_mul_eq_one_right
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem Lattice.next {y q : ℝ} (h : Lattice y q) : Lattice (exp T*y) (exp (-T)*q) := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  refine ⟨3*m+4*n,2*m+3*n, ?_, ?_⟩
  · rw [exp_T]
    push_cast
    linear_combination 2*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · rw [exp_negT]
    push_cast
    linear_combination 2*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem Lattice.prev {y q : ℝ} (h : Lattice y q) : Lattice (exp (-T)*y) (exp T*q) := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  refine ⟨3*m-4*n,3*n-2*m, ?_, ?_⟩
  · rw [exp_negT]
    push_cast
    linear_combination -2*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · rw [exp_T]
    push_cast
    linear_combination -2*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem Lattice.shift {y q : ℝ} (h : Lattice y q) (k : ℤ) :
    Lattice (exp (k*T)*y) (exp (-(k*T))*q) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [add_comm,add_mul,one_mul,neg_add,exp_add,exp_add,mul_assoc,mul_assoc]
    exact ih.next
  | pred n ih =>
    push_cast
    rw [sub_eq_add_neg,add_comm,add_mul,neg_one_mul,neg_add,neg_neg,exp_add,exp_add,
      mul_assoc,mul_assoc]
    push_cast at ih
    exact ih.prev

end

section

/- The periodic function wave has first jet (0,1,0) at the origin.
Use a local trivialization for each pulse. The phase pastes smoothly
at the cut since the pulse vanishes on a whole neighborhood of it. -/
noncomputable def wave (y q : ℝ) :=
  (sin (π*(y+q)) + √2 * sin (π * (√2*(y-q)/2))) / (2*π)

theorem wave_zero : wave 0 0 = 0 := by simp [wave]

theorem wave_lattice {y q : ℝ} (h : Lattice y q) (u v : ℝ) :
    wave (u+y) (v+q) = wave u v := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  have h₁ : π * (u + (m+n*√2) + (v+(m-n*√2))) =
      π*(u+v) + m*(2*π) := by ring
  have h₂ : π * (√2 * (u + (m+n*√2) - (v+(m-n*√2)))/2) =
      π * (√2*(u-v)/2) + n*(2*π) := by
    linear_combination π*(n:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [wave, wave, h₁, h₂, sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem wave_dy : HasDerivAt (fun y => wave y 0) 1 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have h₁ := ((hi.add_const 0).const_mul π).sin
  have h₂ := ((((hi.sub_const 0).const_mul (√2)).div_const 2).const_mul π).sin
  convert (h₁.add (h₂.const_mul (√2))).div_const (2*π) using 1
  all_goals first | rfl | skip
  simp
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem wave_dq : HasDerivAt (fun q => wave 0 q) 0 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have h₁ := ((hi.const_add 0).const_mul π).sin
  have h₂ := ((((hi.const_sub 0).const_mul (√2)).div_const 2).const_mul π).sin
  convert (h₁.add (h₂.const_mul (√2))).div_const (2*π) using 1
  all_goals first | rfl | skip
  simp
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end

section

noncomputable def sheet (c s : ℝ) : ℤ := toIcoDiv T_pos 0 (s-c)
noncomputable def scale (c s : ℝ) := ((4 * sheet c s : ℤ) : ℝ) * T

noncomputable def chart (c k : ℝ) (p : Triple) :=
  exp (4*p.1-k) * pulse c p.1 * wave (exp k * p.2.1) (exp (-k) * p.2.2)

noncomputable def phase (c : ℝ) (p : Triple) := chart c (scale c p.1) p

theorem scale_next (c s : ℝ) : scale c (s+T) = scale c s + 4*T := by
  unfold scale sheet
  rw [add_sub_right_comm,toIcoDiv_add_right]
  push_cast
  ring

theorem phase_next (c s y q : ℝ) :
    phase c (s+T,exp (-4*T)*y,exp (4*T)*q) = phase c (s,y,q) := by
  simp only [phase, chart, scale_next, pulse_per c s]
  rw [← mul_assoc (exp _) (exp _) y, ← mul_assoc (exp _) (exp _) q,
    ← exp_add, ← exp_add]
  ring_nf

theorem phase_lattice (c s y q : ℝ) (m n : ℤ) :
    phase c (s,y+(m+n*√2),q+(m-n*√2)) = phase c (s,y,q) := by
  simp only [phase, chart]
  rw [mul_add _ y, mul_add _ q]
  have h : Lattice (m+n*√2) (m-n*√2) := ⟨m,n,rfl,rfl⟩
  exact congrArg (fun z => exp (4*s-scale c s) * pulse c s * z)
    (wave_lattice (h.shift (4 * sheet c s)) (exp (scale c s)*y) (exp (-scale c s)*q))

theorem chart_smooth (c k : ℝ) : ContDiff ℝ ∞ (chart c k) := by
  have hc := pulse_smooth c
  unfold chart wave
  fun_prop

end

section

theorem sheet_or_pulse (c s : ℝ) :
    (sheet c =ᶠ[𝓝 s] fun _ => sheet c s) ∨ (pulse c =ᶠ[𝓝 s] fun _ => 0) := by
  let k := sheet c s
  have hmem : s-c-k • T ∈ Ico 0 (0+T) := (toIcoDiv_eq_iff T_pos).mp rfl
  rcases hmem.1.eq_or_lt with he | he
  · right
    apply pulse_off
    have hw : wrap (s-c) = 0 := by
      rw [wrap, ← toIcoMod_sub_zsmul T_pos _ (s-c) k, ← he]
      exact wrap_id (by linarith [T_pos]) (by linarith [T_pos])
    rw [hw,abs_zero]
    linarith [T_pos]
  · left
    have hc : ContinuousAt (fun t : ℝ => t-c-k • T) s := by fun_prop
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds
      (show s-c-k • T ∈ Ioo 0 (0+T) from ⟨he,hmem.2⟩))] with t ht
    exact (toIcoDiv_eq_iff T_pos).mpr ⟨ht.1.le,ht.2⟩

theorem phase_smooth (c : ℝ) : ContDiff ℝ ∞ (phase c) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases sheet_or_pulse c p.1 with hs | hz
  · apply (chart_smooth c (scale c p.1)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := p)).eventually hs] with v hv
    change sheet c v.1 = sheet c p.1 at hv
    simp only [phase, scale, hv]
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := p)).eventually hz] with v hv
    change pulse c v.1 = 0 at hv
    simp [phase, chart, hv]

theorem descends (c : ℝ) : Descends (phase c) :=
  ⟨phase_smooth c, phase_next c, phase_lattice c⟩

end

section

theorem phase_origin (c s : ℝ) :
    Force (phase c) s 0 (exp (4*s) * pulse c s) := by
  have ho (r : ℝ) : phase c (r,0,0) = 0 := by simp [phase, chart, wave_zero]
  refine ⟨ho _, ?_, ?_, ?_⟩
  · simp only [ho]
    exact hasDerivAt_const _ _
  · let k := scale c s
    have hd : HasDerivAt (fun u => wave u 0) 1 (exp k*0) := by
      rw [mul_zero]
      exact wave_dy
    have hc := (hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (exp k))).const_mul
      (exp (4*s-k) * pulse c s)
    rw [mul_one,one_mul,mul_right_comm,← exp_add,sub_add_cancel] at hc
    simp only [phase,chart,mul_zero]
    exact hc
  · let k := scale c s
    have hd : HasDerivAt (fun u => wave 0 u) 0 (exp (-k)*0) := by
      rw [mul_zero]
      exact wave_dq
    have hc := (hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (exp (-k)))).const_mul
      (exp (4*s-k) * pulse c s)
    rw [zero_mul,mul_zero] at hc
    simp only [phase,chart,mul_zero]
    exact hc

theorem phase_idle {c s : ℝ} (y : ℝ) (hz : pulse c =ᶠ[𝓝 s] fun _ => 0) :
    Force (phase c) s y (exp (4*s) * pulse c s) := by
  have he : pulse c s = 0 := hz.eq_of_nhds
  refine ⟨by simp [phase,chart,he], ?_, ?_, ?_⟩
  · apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hz] with t ht
    simp [phase,chart,show pulse c t = 0 from ht]
  · simp [phase,chart,he]
    exact hasDerivAt_const _ _
  · simp [phase,chart,he]
    exact hasDerivAt_const _ _

end

section

-- Realize the transfer in finite affine time and check Hamilton's equations.
noncomputable def vertical (t : ℝ) := -log (1-t)
noncomputable def boost (t : ℝ) := exp (vertical t)

theorem up {t : ℝ} (ht : t < 1) : boost t = (1-t)⁻¹ := by
  rw [boost, vertical, exp_neg, exp_log (sub_pos.mpr ht)]

theorem vertical_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt vertical (boost t) t := by
  rw [up ht]
  have h := (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht).ne').neg
  simpa only [neg_div, neg_neg,one_div] using! h

theorem boost_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt boost (exp (2*vertical t)) t := by
  rw [two_mul,exp_add]
  exact (vertical_deriv ht).exp

theorem boost_escape : Tendsto boost (𝓝[<] 1) atTop := by
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
      simpa using (hc.continuousWithinAt (s := Iio 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < 1 from ht)
  apply (tendsto_inv_nhdsGT_zero.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (up (show t < 1 from ht)).symm

noncomputable def path (c : ℝ) (g : Curve) (t : ℝ) :=
  exp (-2*vertical t) * track c g (vertical t)

noncomputable def momentum (c t : ℝ) := exp (3*vertical t) * amp c (vertical t)

noncomputable def kick (c t : ℝ) := exp (4*vertical t) * pulse c (vertical t)

theorem Cell.phase_force {c : ℝ} {g : Curve} (hg : Cell c g) (t : ℝ) :
    Force (phase c) (vertical t) (path c g t) (kick c t) := by
  by_cases h : 3*T/10 < |wrap (vertical t-c)|
  · rw [path,(hg.outside h).1,mul_zero]
    exact phase_origin _ _
  · exact phase_idle _ (pulse_off (by linarith [T_pos]))

end

section

theorem scaled_deriv {g : Curve} (hg : ContDiff ℝ ∞ g) (k : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun r => exp (k*vertical r) * g (vertical r))
      (exp ((k+1)*vertical t) * (deriv g (vertical t)+k*g (vertical t))) t := by
  have hs := vertical_deriv ht
  have hd := ((hs.const_mul k).exp).mul ((d_smooth hg _).comp t hs)
  rw [add_mul,one_mul,exp_add]
  convert hd using 1
  all_goals first | rfl | (simp only [boost, Function.comp_apply]; ring)

theorem Cell.path_deriv {c : ℝ} {g : Curve} (hg : Cell c g) {t : ℝ} (ht : t < 1) :
    HasDerivAt (path c g) (exp (-vertical t) * rate c g (vertical t)) t := by
  have hd := scaled_deriv hg.track_smooth (-2) ht
  rw [show (-2:ℝ)+1 = -1 by norm_num, neg_one_mul, neg_mul, ← sub_eq_add_neg] at hd
  exact hd

theorem momentum_deriv (c : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (momentum c) (kick c t) t := by
  have hd := scaled_deriv (amp_smooth c) 3 ht
  rw [show (3:ℝ)+1 = 4 by norm_num] at hd
  exact hd

theorem trajectory_energy (t : ℝ) :
    boost t ^ 2 / 2 + exp (-vertical t) *
      (a (vertical t)*momentum 0 t + b (vertical t)*momentum (T/2) t) = 0 := by
  unfold boost momentum
  have e : exp (-vertical t)*exp (3*vertical t) = exp (vertical t)^2 := by
    rw [← exp_add, pow_two, ← exp_add]
    congr 1
    ring
  linear_combination exp (vertical t)^2 * weighted (vertical t) +
    (a (vertical t)*amp 0 (vertical t) + b (vertical t)*amp (T/2) (vertical t)) * e

end

section

theorem vertical_force {t : ℝ} (ht : t < 1) :
    HasDerivAt boost (-deriv (fun u => exp (-u) *
      (a u * momentum 0 t + b u * momentum (T/2) t)) (vertical t)) t := by
  let r := vertical t
  have h := ((hasDerivAt_id' r).neg.exp).mul
    (((d_smooth regular.1 r).mul_const (momentum 0 t)).add
      ((d_smooth regular.2.1 r).mul_const (momentum (T/2) t)))
  have e : exp (-r)*exp (3*r) = exp (2*r) := by
    rw [← exp_add]; congr 1; ring
  convert boost_deriv ht using 1
  change -deriv (fun u => exp (-u) * (a u * momentum 0 t + b u * momentum (T/2) t)) r =
    exp (2*r)
  rw [show deriv (fun u => exp (-u) * (a u * momentum 0 t + b u * momentum (T/2) t)) r =
    exp (-r) * -1 * (a r * momentum 0 t + b r * momentum (T/2) t) +
    exp (-r) * (deriv a r * momentum 0 t + deriv b r * momentum (T/2) t) from h.deriv]
  unfold momentum
  rw [show vertical t = r from rfl]
  linear_combination exp (-r) * exp (3*r) * weighted r -
    exp (-r) * exp (3*r) * weighted_deriv r + e

end

section

theorem primitive {u : Curve} (hu : ∀ t : ℝ, t < 1 → ContinuousAt u t) :
    ∃ x : Curve, ∀ t : ℝ, t < 1 → HasDerivAt x (u t) t := by
  refine ⟨fun t => ∫ s in (0:ℝ)..t, u s, fun t ht =>
    intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hu t ht)⟩
  · apply ContinuousOn.intervalIntegrable
    intro s hs
    exact (hu s (hs.2.trans_lt (max_lt zero_lt_one ht))).continuousWithinAt
  · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Iio hu _ ht

theorem escapes : Escapes a b (phase 0) (phase (T/2)) := by
  let U : Curve := fun t => exp (-vertical t) *
    (a (vertical t)*momentum 0 t + b (vertical t)*momentum (T/2) t)
  let W : Curve := fun t => exp (-vertical t) *
    (-b (vertical t)*momentum 0 t + a (vertical t)*momentum (T/2) t)
  have hc (t : ℝ) (ht : t < 1) : ContinuousAt U t ∧ ContinuousAt W t := by
    have hs := (vertical_deriv ht).continuousAt
    have ha := regular.1.continuous
    have hb := regular.2.1.continuous
    have hm (c : ℝ) := (momentum_deriv c ht).continuousAt
    unfold U W
    constructor <;> fun_prop
  obtain ⟨x,hx⟩ := primitive (u := U) (fun t ht => (hc t ht).1)
  obtain ⟨y,hy⟩ := primitive (u := W) (fun t ht => (hc t ht).2)
  refine ⟨vertical,boost,x,y,path 0 w,path (T/2) other,momentum 0,momentum (T/2),
    kick 0,kick (T/2),boost_escape,fun t ht => ?_⟩
  exact ⟨trajectory_energy t, vertical_deriv ht, vertical_force ht, hx t ht,hy t ht,
    first_cell.path_deriv ht,second_cell.path_deriv ht,first_cell.phase_force t,
    second_cell.phase_force t,momentum_deriv _ ht,momentum_deriv _ ht⟩

end

end OMA.S_mo_323363

open OMA.S_mo_323363

theorem OMA.solution : type_of% @OMA.S_mo_323363.main :=
  ⟨a,b,phase 0,phase (T/2),regular,complete,descends 0,descends (T/2),escapes⟩
