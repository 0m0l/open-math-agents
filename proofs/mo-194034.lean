import OMAStatements.S_mo_194034
import Mathlib
open Set Filter
open scoped Topology
open OMA.S_mo_194034

namespace OMA_Helpers

private def unitInterval : Set ℝ := Icc 0 1

private theorem unit_subset : unitInterval ⊆ radialInterval := by
  intro x hx
  exact ⟨by linarith [hx.1], hx.2⟩

private noncomputable def cap (r t : ℝ) : ℝ :=
  (1 - t) / 16 * Real.exp (-r / 2)

private theorem cap_cont : Continuous (fun z : ℝ × ℝ => cap z.1 z.2) := by
  unfold cap
  fun_prop

private theorem cap_space (r t : ℝ) :
    HasDerivAt (fun x => cap x t) (-cap r t / 2) r := by
  have h : HasDerivAt (fun x : ℝ => -x / 2) ((-1 : ℝ) / 2) r :=
    (hasDerivAt_id r).neg.div_const 2
  have he : -cap r t / 2 = (1 - t) / 16 * (Real.exp (-r / 2) * (-1 / 2)) := by
    unfold cap
    ring
  rw [he]
  exact h.exp.const_mul ((1 - t) / 16)

private theorem cap_time (r t : ℝ) :
    HasDerivAt (cap r) (-Real.exp (-r / 2) / 16) t := by
  have h : HasDerivAt (fun s : ℝ => (1 - s) / 16) ((0 - 1) / 16) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 16
  have he : -Real.exp (-r / 2) / 16 = (0 - 1) / 16 * Real.exp (-r / 2) := by ring
  rw [he]
  exact h.mul_const _

private theorem cap_le (r t : ℝ) (hr : 0 ≤ r) (ht : t ∈ unitInterval) :
    cap r t ≤ 1 / 16 := by
  have he : Real.exp (-r / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold cap
  calc
    _ ≤ (1 - t) / 16 * 1 := mul_le_mul_of_nonneg_left he (by linarith [ht.2])
    _ ≤ _ := by linarith [ht.1]

private theorem max_slope {s : Set ℝ} {g : ℝ → ℝ} {a b d : ℝ}
    (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s)
    (hm : IsMaxOn g s a) (hd : HasDerivWithinAt g d s a) :
    (b - a) * d ≤ 0 := by
  have h := hm.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset ha hb))
  simpa using h

private theorem second_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hmax : IsLocalMax g a) (hc : ContinuousAt g a) :
    deriv (deriv g) a ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [hmax, hmin] with x hx hy
    exact le_antisymm hx hy
  have hzero : deriv (deriv g) a = 0 := by
    rw [he.deriv.deriv_eq]
    simp
  linarith

private theorem first_contact {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (radialInterval ×ˢ Ici 0))
    (hinit : ∀ r ∈ unitInterval, u r 0 < cap r 0)
    (hpos : 0 < u 0 1) :
    ∃ r ∈ unitInterval, ∃ t ∈ Ioc (0 : ℝ) 1,
      u r t = cap r t ∧
      (∀ x ∈ unitInterval, u x t ≤ cap x t) ∧
      (∀ s ∈ Ico 0 t, u r s < cap r s) := by
  let box := unitInterval ×ˢ unitInterval
  let gap := fun z : ℝ × ℝ => u z.1 z.2 - cap z.1 z.2
  have hgap : ContinuousOn gap box :=
    (hc.mono fun _ hz => ⟨unit_subset hz.1, hz.2.1⟩).sub cap_cont.continuousOn
  let hit := box ∩ gap ⁻¹' Ici 0
  have hclosed : IsClosed hit :=
    hgap.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici
  have hcompact : IsCompact hit :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed inter_subset_left
  have hne : hit.Nonempty := by
    refine ⟨(0, 1), ⟨by norm_num [box, unitInterval], ?_⟩⟩
    change 0 ≤ u 0 1 - cap 0 1
    simpa [cap] using hpos.le
  obtain ⟨⟨r, t⟩, hrt, hmin⟩ := hcompact.exists_isMinOn hne continuous_snd.continuousOn
  have hr : r ∈ unitInterval := hrt.1.1
  have ht : t ∈ unitInterval := hrt.1.2
  have hrtgap : cap r t ≤ u r t := sub_nonneg.mp hrt.2
  have htpos : 0 < t := by
    by_contra! hn
    obtain rfl : t = 0 := le_antisymm hn ht.1
    exact (not_le_of_gt (hinit r hr)) hrtgap
  have hbefore : ∀ x ∈ unitInterval, ∀ s ∈ Ico 0 t, u x s < cap x s := by
    intro x hx s hs
    by_contra! hn
    have hmem : (x, s) ∈ hit := ⟨⟨hx, hs.1, hs.2.le.trans ht.2⟩, sub_nonneg.mpr hn⟩
    exact (not_le_of_gt hs.2) (hmin hmem)
  have hslice : ∀ x ∈ unitInterval, u x t ≤ cap x t := by
    intro x hx
    by_contra! hn
    have hc' : ContinuousOn (fun s => u x s - cap x s) (Icc 0 t) := by
      exact hgap.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hx, hs.1, hs.2.trans ht.2⟩)
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc ht.1 hc'
      (show (0 : ℝ) ∈ Icc (u x 0 - cap x 0) (u x t - cap x t) by
        exact ⟨sub_nonpos.mpr (hinit x hx).le, sub_nonneg.mpr hn.le⟩)
    have hst : s < t := lt_of_le_of_ne hs.2 (by
      intro he
      subst s
      exact (sub_ne_zero.mpr hn.ne') hzero)
    exact (ne_of_lt (hbefore x hx s ⟨hs.1, hst⟩)) (sub_eq_zero.mp hzero)
  exact ⟨r, hr, t, ⟨htpos, ht.2⟩, le_antisymm (hslice r hr) hrtgap, hslice, hbefore r hr⟩

private theorem small_factor {k a : ℝ} (hk : k ≤ 1) (ha : a ≤ 1 / 16) :
    boundaryFactor k a ≤ -3 / 4 := by
  have hs : Real.sqrt a ≤ 1 / 4 := by
    calc
      _ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt ha
      _ = _ := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg a)
  unfold boundaryFactor
  linarith

private theorem no_solution {k : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hinit : ∀ r ∈ unitInterval, f r < cap r 0)
    (hsol : SolvesGlobally k f u) : False := by
  rcases hsol with ⟨hc, hsmooth, hstart, hpos, hbc, hpde⟩
  have hr0 : (0 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hr1 : (1 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  obtain ⟨r, hr, t, ht, heq, hslice, hbefore⟩ := first_contact hc
    (fun x hx => by rw [hstart x (unit_subset hx)]; exact hinit x hx)
    (hpos 1 (by norm_num) 0 (unit_subset hr0)).1
  have htp : t ∈ positiveTime := ht.1
  have htn : t ∈ Ici (0 : ℝ) := ht.1.le
  have htlt : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    have h := (hpos t htn r (unit_subset hr)).1
    rw [heq, he] at h
    simp [cap] at h)
  have hb : boundaryFactor k (u 1 t) ≤ -3 / 4 :=
    small_factor hk' ((hslice 1 hr1).trans (cap_le 1 t zero_le_one ⟨htn, ht.2⟩))
  have hlarge : -1 ≤ boundaryFactor k (u 1 t) := by
    unfold boundaryFactor
    linarith [mul_nonneg hk (Real.sqrt_nonneg (u 1 t))]
  have hspaceDiff : DifferentiableOn ℝ (fun x => u x t) radialInterval := by
    intro x hx
    have hc' : ContDiffWithinAt ℝ ⊤ (fun y => u y t) radialInterval x := by
      change ContDiffWithinAt ℝ ⊤
        ((fun z : ℝ × ℝ => u z.1 z.2) ∘ fun y : ℝ => (y, t)) radialInterval x
      exact (hsmooth (x, t) ⟨hx, htp⟩).comp x
        (by fun_prop : ContDiffWithinAt ℝ ⊤ (fun y : ℝ => (y, t)) radialInterval x)
        (show MapsTo (fun y : ℝ => (y, t)) radialInterval (radialInterval ×ˢ positiveTime)
          from fun _ hy => ⟨hy, htp⟩)
    exact hc'.differentiableWithinAt (by simp)
  have hspaceAt (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      DifferentiableAt ℝ (fun y => u y t) x :=
    (hspaceDiff x ⟨hx.1.le, hx.2.le⟩).differentiableAt
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
        (show Ioo (-1 : ℝ) 1 ⊆ radialInterval from fun _ hy => ⟨hy.1.le, hy.2.le⟩))
  have hmax : IsMaxOn (fun x => u x t - cap x t) unitInterval r := by
    intro x hx
    change u x t - cap x t ≤ u r t - cap r t
    linarith [hslice x hx]
  have hrpos : 0 < r := by
    by_contra! hn
    obtain rfl : r = 0 := le_antisymm hn hr.1
    have hd := (hspaceAt 0 (by norm_num)).hasDerivAt
    rw [(hbc t htp).1] at hd
    have h := max_slope (convex_Icc 0 1) hr0 hr1 hmax
      (hd.sub (cap_space 0 t)).hasDerivWithinAt
    have hw : 0 < cap 0 t := by unfold cap; positivity
    norm_num at h
    linarith
  have hrlt : r < 1 := by
    by_contra! hn
    obtain rfl : r = 1 := le_antisymm hr.2 hn
    have hd : HasDerivWithinAt (fun x => u x t)
        (2 * u 1 t * boundaryFactor k (u 1 t)) unitInterval 1 := by
      have hd := (hspaceDiff 1 (unit_subset hr1)).hasDerivWithinAt.mono unit_subset
      rw [(hbc t htp).2] at hd
      exact hd
    have h := max_slope (convex_Icc 0 1) hr1 hr0 hmax
      (hd.sub (cap_space 1 t).hasDerivWithinAt)
    have hu := (hpos t htn 1 (unit_subset hr1)).1
    rw [← heq] at h
    norm_num at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.le (show boundaryFactor k (u 1 t) + 3 / 4 ≤ 0 by linarith)]
  have htime : IsMaxOn (fun s => u r s - cap r s) (Icc 0 t) t := by
    intro s hs
    change u r s - cap r s ≤ u r t - cap r t
    rcases eq_or_lt_of_le hs.2 with he | hl
    · simp [he]
    · linarith [hbefore s ⟨hs.1, hl⟩]
  have htDiff : DifferentiableAt ℝ (u r) t := by
    have hc' : ContDiffWithinAt ℝ ⊤ (u r) positiveTime t :=
      (hsmooth (r, t) ⟨unit_subset hr, htp⟩).comp t
        (by fun_prop : ContDiffWithinAt ℝ ⊤ (fun s : ℝ => (r, s)) positiveTime t)
        (fun _ hx => ⟨unit_subset hr, hx⟩)
    exact (hc'.differentiableWithinAt (by simp)).differentiableAt (Ioi_mem_nhds ht.1)
  have htlower : -1 / 16 ≤ deriv (u r) t := by
    have hh := max_slope (convex_Icc 0 t) ⟨htn, le_rfl⟩ ⟨le_rfl, htn⟩ htime
      (htDiff.hasDerivAt.sub (cap_time r t)).hasDerivWithinAt
    have hm : 0 ≤ deriv (u r) t - (-Real.exp (-r / 2) / 16) := by
      by_contra! hn
      have hp := mul_pos_of_neg_of_neg (show 0 - t < 0 by linarith [ht.1]) hn
      exact (not_lt_of_ge hh) hp
    have he : Real.exp (-r / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  let g := fun x => logProfile u t x + x / 2
  have hlogdiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (logProfile u t) x := by
    intro x hx
    have hx' : x ∈ radialInterval := unit_subset ⟨hx.1.le, hx.2.le⟩
    exact (hspaceAt x ⟨by linarith [hx.1], hx.2⟩).log (hpos t htn x hx').1.ne'
  have hevent : ∀ᶠ x in 𝓝 r, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hrpos hrlt
  have hgmax : IsLocalMax g r := by
    apply IsMaxOn.isLocalMax (s := unitInterval) _ (mem_of_superset hevent fun x hx =>
      ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    have hlog : ∀ y : ℝ, Real.log (cap y t) =
        Real.log ((1 - t) / 16) - y / 2 := by
      intro y
      unfold cap
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hc : logProfile u t x ≤ Real.log (cap x t) :=
      Real.strictMonoOn_log.monotoneOn (hpos t htn x (unit_subset hx)).1
        (show 0 < cap x t by unfold cap; positivity) (hslice x hx)
    change logProfile u t x + x / 2 ≤ logProfile u t r + r / 2
    have hgr : logProfile u t r = Real.log (cap r t) := congrArg Real.log heq
    rw [hlog] at hc
    rw [hgr, hlog]
    linarith
  have hdg : deriv g =ᶠ[𝓝 r] (fun x => deriv (logProfile u t) x + 1 / 2) := by
    filter_upwards [hevent] with x hx
    exact ((hlogdiff x hx).hasDerivAt.add ((hasDerivAt_id x).div_const 2)).deriv
  have hfirst : deriv (logProfile u t) r = -1 / 2 := by
    have hh := hdg.self_of_nhds
    linarith [hgmax.deriv_eq_zero]
  have hsecond : deriv (deriv (logProfile u t)) r ≤ 0 := by
    have hh := second_nonpos hgmax
      ((hlogdiff r ⟨hrpos, hrlt⟩).continuousAt.add
        (continuousAt_id.div_const (2 : ℝ)))
    rwa [hdg.deriv_eq, deriv_add_const] at hh
  have hsrc : -4 * u r t * boundaryFactor k (u 1 t) ≤ 1 / 4 := by
    have hu := (hpos t htn r (unit_subset hr)).1
    have hbound := (hslice r hr).trans (cap_le r t hrpos.le ⟨htn, ht.2⟩)
    nlinarith [mul_nonneg hu.le (show 0 ≤ boundaryFactor k (u 1 t) + 1 by linarith)]
  have hinv : 1 ≤ 1 / r := (le_div_iff₀ hrpos).mpr (by simpa using hr.2)
  have hp := hpde t htp r ⟨hrpos, hrlt⟩
  rw [hfirst] at hp
  linarith

private theorem initial_exists {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    ∃ f : ℝ → ℝ, IsInitialData k f ∧ ∀ r ∈ unitInterval, f r < cap r 0 := by
  let c : ℝ := 1 / 256
  let b := boundaryFactor k c
  let f := fun r : ℝ => c * (1 + b * (r ^ 2 - 1))
  have hb : b ≤ 0 := le_trans (small_factor hk' (show c ≤ 1 / 16 by norm_num [c])) (by norm_num)
  have hb' : -1 ≤ b := by
    change -1 ≤ k * Real.sqrt c - 1
    linarith [mul_nonneg hk (Real.sqrt_nonneg c)]
  have hfc : ContDiff ℝ ⊤ f := by unfold f; fun_prop
  have hf1 : f 1 = c := by simp [f]
  have hdf : HasDerivAt f (2 * c * b) 1 := by
    have h : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * 1 ^ (2 - 1) * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1
    have he : 2 * c * b = c * (0 + b * (2 * 1 ^ (2 - 1 : ℕ) * 1)) := by ring
    rw [he]
    exact ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (h.const_mul b)).const_mul c
  refine ⟨f, ⟨hfc.contDiffOn, ?_, ?_⟩, ?_⟩
  · intro r hr
    have hs : r ^ 2 - 1 ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith [hr.2])
        (show 0 ≤ 1 + r by linarith [hr.1])]
    constructor
    · have h := mul_nonneg_of_nonpos_of_nonpos hb hs
      unfold f c
      positivity
    · simp [f]
  · have hr : (1 : ℝ) ∈ radialInterval := by norm_num [radialInterval]
    have hh : UniqueDiffWithinAt ℝ radialInterval 1 :=
      uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 hr
    rw [hdf.hasDerivWithinAt.derivWithin hh, hf1]
  · intro r hr
    have h1 : 0 ≤ r ^ 2 := sq_nonneg r
    have h2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    have h3 : b * (r ^ 2 - 1) ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ b + 1 by linarith) (show 0 ≤ 1 - r ^ 2 by linarith)]
    have h4 : 1 / 2 ≤ Real.exp (-r / 2) := by
      linarith [Real.add_one_le_exp (-r / 2), hr.2]
    unfold f cap c
    linarith

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194034.main) := by
  rintro ⟨k₀, hk₀, h⟩
  let k := min (k₀ / 2) 1
  have hk : 0 < k := lt_min (by linarith) zero_lt_one
  have hk' : k ≤ 1 := min_le_right _ _
  have hkk : k < k₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨f, hf, hsmall⟩ := OMA_Helpers.initial_exists hk.le hk'
  obtain ⟨u, hu⟩ := h k hk hkk f hf
  exact OMA_Helpers.no_solution hk.le hk' hsmall hu
