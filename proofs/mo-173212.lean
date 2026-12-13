import OMAStatements.S_mo_173212
import Mathlib

open MeasureTheory Filter Topology Set

namespace D9

/-- core: integral of y^b on (0, r]. -/
theorem core_Ioc {b r : ℝ} (hb : -1 < b) (hr : 0 ≤ r) :
    ∫⁻ y in Ioc 0 r, ENNReal.ofReal (y ^ b) = ENNReal.ofReal (r ^ (b + 1) / (b + 1)) := by
  have hint : IntegrableOn (fun y : ℝ => y ^ b) (Ioc 0 r) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hb
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le hr, integral_rpow (Or.inl hb)]
    rw [Real.zero_rpow (by linarith), sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact Real.rpow_nonneg hy.1.le _

theorem core_Icc {b r : ℝ} (hb : -1 < b) (hr : 0 ≤ r) :
    ∫⁻ y in Icc 0 r, ENNReal.ofReal (y ^ b) = ENNReal.ofReal (r ^ (b + 1) / (b + 1)) := by
  rw [← core_Ioc hb hr]
  exact setLIntegral_congr Ioc_ae_eq_Icc.symm

theorem right_piece {b r v : ℝ} (hb : -1 < b) (hr : 0 ≤ r) :
    ∫⁻ u in Icc v (v + r), ENNReal.ofReal (|u - v| ^ b) =
      ENNReal.ofReal (r ^ (b + 1) / (b + 1)) := by
  rw [← core_Icc hb hr, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc]
  rw [← lintegral_add_right_eq_self _ v]
  congr 1
  ext x
  simp only [indicator, mem_Icc]
  by_cases h : 0 ≤ x ∧ x ≤ r
  · rw [if_pos ⟨by linarith, by linarith⟩, if_pos h, add_sub_cancel_right, abs_of_nonneg h.1]
  · rw [if_neg, if_neg h]
    rintro ⟨h1, h2⟩
    exact h ⟨by linarith, by linarith⟩

theorem left_piece {b r v : ℝ} (hb : -1 < b) (hr : 0 ≤ r) :
    ∫⁻ u in Icc (v - r) v, ENNReal.ofReal (|u - v| ^ b) =
      ENNReal.ofReal (r ^ (b + 1) / (b + 1)) := by
  rw [← core_Icc hb hr, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc]
  rw [← lintegral_sub_left_eq_self _ v]
  congr 1
  ext x
  simp only [indicator, mem_Icc]
  by_cases h : 0 ≤ x ∧ x ≤ r
  · rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
    rw [show v - x - v = -x by ring, abs_neg, abs_of_nonneg h.1]
  · rw [if_neg, if_neg h]
    rintro ⟨h1, h2⟩
    exact h ⟨by linarith, by linarith⟩

/-- main 1D formula. -/
theorem icc_formula {b α β v : ℝ} (hb : -1 < b) (h1 : α ≤ v) (h2 : v ≤ β) :
    ∫⁻ u in Icc α β, ENNReal.ofReal (|u - v| ^ b) =
      ENNReal.ofReal ((v - α) ^ (b + 1) / (b + 1)) +
        ENNReal.ofReal ((β - v) ^ (b + 1) / (b + 1)) := by
  have hsplit : Icc α β = Icc α v ∪ Ioc v β := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; constructor
    · rintro ⟨a, c⟩; by_cases hx : x ≤ v
      · exact Or.inl ⟨a, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, c⟩
    · rintro (⟨a, c⟩ | ⟨a, c⟩)
      · exact ⟨a, by linarith⟩
      · exact ⟨by linarith, c⟩
  rw [hsplit, lintegral_union measurableSet_Ioc]
  · have e1 := left_piece (v := v) hb (sub_nonneg.2 h1)
    have e2 := right_piece (v := v) hb (sub_nonneg.2 h2)
    rw [sub_sub_cancel] at e1
    rw [add_sub_cancel] at e2
    rw [e1, ← e2]
    congr 1
    exact setLIntegral_congr Ioc_ae_eq_Icc
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith


noncomputable def mg (t b v : ℝ) : ENNReal := ∫⁻ u in Icc 0 t, ENNReal.ofReal ((b + 1) * |u - v| ^ b)

theorem mg_pull (t b v : ℝ) (hb : -1 < b) :
    mg t b v = ENNReal.ofReal (b + 1) * ∫⁻ u in Icc 0 t, ENNReal.ofReal (|u - v| ^ b) := by
  unfold mg
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext u
  rw [ENNReal.ofReal_mul (by linarith)]

theorem mg_eq {t b v : ℝ} (hb : -1 < b) (h0 : 0 ≤ v) (hv : v ≤ t) :
    mg t b v = ENNReal.ofReal (v ^ (b + 1) + (t - v) ^ (b + 1)) := by
  have hε : 0 < b + 1 := by linarith
  rw [mg_pull t b v hb, icc_formula hb h0 hv, sub_zero,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg h0 _) hε.le)
      (div_nonneg (Real.rpow_nonneg (by linarith) _) hε.le), ← ENNReal.ofReal_mul hε.le]
  congr 1
  field_simp

theorem mg_le {t b v T : ℝ} (hb : -1 < b) (ht : t ≤ T) (h0 : 0 ≤ v) (hvT : v ≤ T) :
    mg t b v ≤ ENNReal.ofReal (2 * T ^ (b + 1)) := by
  have hT : 0 ≤ T := le_trans h0 hvT
  have hε : 0 < b + 1 := by linarith
  rw [mg_pull t b v hb]
  calc _ ≤ ENNReal.ofReal (b + 1) * ∫⁻ u in Icc (v - T) (v + T), ENNReal.ofReal (|u - v| ^ b) := by
        gcongr ENNReal.ofReal (b + 1) * ?_
        apply lintegral_mono_set
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    _ = _ := by
        rw [icc_formula hb (by linarith) (by linarith), sub_sub_cancel, add_sub_cancel_left,
          ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hT _) hε.le)
            (div_nonneg (Real.rpow_nonneg hT _) hε.le), ← ENNReal.ofReal_mul hε.le]
        congr 1
        field_simp
        ring

theorem mg_le_far {t b v : ℝ} (hb : -1 < b) (hb0 : b ≤ 0) (ht : 0 ≤ t) (hv : t < v) :
    mg t b v ≤ ENNReal.ofReal ((b + 1) * (v - t) ^ b * t) := by
  unfold mg
  calc _ ≤ ∫⁻ u in Icc 0 t, ENNReal.ofReal ((b + 1) * (v - t) ^ b) := by
        apply setLIntegral_mono measurable_const
        intro u hu
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.rpow_le_rpow_of_nonpos (by linarith) _ hb0
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
        linarith [hu.2]
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)

theorem mg_meas (t b : ℝ) : Measurable (fun v => mg t b v) := by
  unfold mg
  have : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((b + 1) * |z.2 - z.1| ^ b)) := by
    fun_prop
  exact this.lintegral_prod_right'

abbrev L : Filter (ℝ × ℝ) := 𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))

theorem L_snd : Tendsto (fun p : ℝ × ℝ => p.2 + 1) L (𝓝 0) := by
  have : Tendsto (fun p : ℝ × ℝ => p.2 + 1) (𝓝 ((0 : ℝ), (-1 : ℝ))) (𝓝 ((-1 : ℝ) + 1)) :=
    ((continuous_snd.add continuous_const).tendsto _)
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem L_snd' : Tendsto (fun p : ℝ × ℝ => p.2) L (𝓝 (-1)) := by
  have : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 ((0 : ℝ), (-1 : ℝ))) (𝓝 (-1)) :=
    (continuous_snd.tendsto _)
  exact this.mono_left nhdsWithin_le_nhds

theorem L_fst : Tendsto (fun p : ℝ × ℝ => p.1) L (𝓝 0) := by
  have : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 ((0 : ℝ), (-1 : ℝ))) (𝓝 0) :=
    (continuous_fst.tendsto _)
  exact this.mono_left nhdsWithin_le_nhds

theorem L_ev : ∀ᶠ p in L, -1 < p.2 ∧ p.2 ≤ 0 ∧ |p.1| ≤ 1 / 2 := by
  have h1 : ∀ᶠ p in L, -1 < p.2 := self_mem_nhdsWithin
  have h2 : ∀ᶠ p in L, p.2 + 1 < 1 := L_snd.eventually (gt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ p in L, |p.1| < 1 / 2 := by
    have := L_fst.eventually (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [this] with p hp
    simpa [Real.dist_eq] using hp
  filter_upwards [h1, h2, h3] with p a b c
  exact ⟨a, by linarith, c.le⟩

theorem tendsto_rpow_eps {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ × ℝ => x ^ (p.2 + 1)) L (𝓝 1) := by
  have := ((Real.continuousAt_const_rpow hx.ne').tendsto.comp L_snd)
  rw [Real.rpow_zero] at this
  exact this

theorem ae_ne_real (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  simp

theorem mg_lim {t v : ℝ} (h0 : 0 < v) (hvt : v ≠ t) (ht : 0 ≤ t) :
    Tendsto (fun p : ℝ × ℝ => mg t p.2 v) L
      (𝓝 ((Iio t).indicator (fun _ => (2 : ENNReal)) v)) := by
  rcases lt_or_gt_of_ne hvt with h | h
  · rw [indicator_of_mem (show v ∈ Iio t from h)]
    have e : ∀ᶠ p in L, ENNReal.ofReal (v ^ (p.2 + 1) + (t - v) ^ (p.2 + 1)) = mg t p.2 v := by
      filter_upwards [L_ev] with p hp
      rw [mg_eq hp.1 h0.le h.le]
    refine Tendsto.congr' e ?_
    have := (tendsto_rpow_eps h0).add (tendsto_rpow_eps (sub_pos.2 h))
    have := ENNReal.tendsto_ofReal this
    convert this using 2
    norm_num
  · rw [indicator_of_notMem (show v ∉ Iio t from fun hh => by simp at hh; linarith)]
    have hb : Tendsto (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 + 1) * (v - t) ^ p.2 * t)) L
        (𝓝 (ENNReal.ofReal (0 * (v - t) ^ (-1 : ℝ) * t))) := by
      apply ENNReal.tendsto_ofReal
      apply Tendsto.mul_const
      apply L_snd.mul
      exact ((Real.continuousAt_const_rpow (sub_pos.2 h).ne').tendsto.comp L_snd')
    simp only [zero_mul, ENNReal.ofReal_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [L_ev] with p hp
    exact mg_le_far hp.1 hp.2.1 ht h

theorem int_indicator {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫⁻ v in Icc 0 s, (Iio t).indicator (fun _ => (2 : ENNReal)) v =
      2 * ENNReal.ofReal (min s t) := by
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  congr 1
  rcases le_or_gt t s with h | h
  · rw [min_eq_right h, show Iio t ∩ Icc 0 s = Ico 0 t by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
      · rintro ⟨b, a⟩; exact ⟨a, b, by linarith⟩, Real.volume_Ico, sub_zero]
  · rw [min_eq_left h.le, show Iio t ∩ Icc 0 s = Icc 0 s by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc]; constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, c⟩
      · rintro ⟨b, c⟩; exact ⟨by linarith, b, c⟩, Real.volume_Icc, sub_zero]

/-- generic DCT on a box with a constant bound. -/
theorem dct_box {s : ℝ} {F : ℝ × ℝ → ℝ → ENNReal} {f : ℝ → ENNReal} (K : ENNReal) (hK : K ≠ ⊤)
    (hmeas : ∀ᶠ p in L, Measurable (F p)) (hb : ∀ᶠ p in L, ∀ v ∈ Icc 0 s, F p v ≤ K)
    (hlim : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ Icc 0 s → Tendsto (fun p => F p v) L (𝓝 (f v))) :
    Tendsto (fun p => ∫⁻ v in Icc 0 s, F p v) L (𝓝 (∫⁻ v in Icc 0 s, f v)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => K) hmeas ?_ ?_ ?_
  · filter_upwards [hb] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact hp v hv
  · rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top
  · exact (ae_restrict_iff' measurableSet_Icc).2 hlim

theorem P_lim {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ v in Icc 0 s, mg t p.2 v) L
      (𝓝 (2 * ENNReal.ofReal (min s t))) := by
  rw [← int_indicator hs ht]
  set T := max (max s t) 1
  refine dct_box (ENNReal.ofReal (2 * T)) ENNReal.ofReal_ne_top
    (Eventually.of_forall fun p => mg_meas t p.2) ?_ ?_
  · filter_upwards [L_ev] with p hp
    intro v hv
    refine (mg_le (T := T) hp.1 (le_trans (le_max_right s t) (le_max_left (max s t) 1)) hv.1
      (le_trans hv.2 (le_trans (le_max_left s t) (le_max_left (max s t) 1)))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have : T ^ (p.2 + 1) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith [hp.2.1])
    rw [Real.rpow_one] at this
    linarith
  · filter_upwards [ae_ne_real 0, ae_ne_real t] with v h1 h2 hv
    exact mg_lim (lt_of_le_of_ne hv.1 (Ne.symm h1)) h2 ht


theorem rpow_small {y T c : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T) (hT : 1 ≤ T) (hc : |c| ≤ 1 / 2) :
    y ^ c ≤ y ^ (-1 / 2 : ℝ) + T := by
  have hc1 := (abs_le.1 hc).1
  have hc2 := (abs_le.1 hc).2
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    have : (0 : ℝ) ^ c ≤ 1 := by
      rcases eq_or_ne c 0 with h' | h'
      · simp [h']
      · rw [Real.zero_rpow h']; norm_num
    have h2 : (0 : ℝ) ≤ (0 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg le_rfl _
    linarith
  · rcases le_or_gt y 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge h h1 (show (-1 / 2 : ℝ) ≤ c by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h1.le (show c ≤ 1 by linarith)
      rw [Real.rpow_one] at this
      have h2 : (0 : ℝ) ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy _
      linarith

theorem half_int {s' T u : ℝ} (hs : 0 ≤ s') (hsT : s' ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∫⁻ w in Icc 0 s', ENNReal.ofReal (|u - w| ^ (-1 / 2 : ℝ)) ≤
      ENNReal.ofReal (4 * T ^ (1 / 2 : ℝ)) := by
  have hT : 0 ≤ T := le_trans hu0 huT
  calc _ ≤ ∫⁻ w in Icc (u - T) (u + T), ENNReal.ofReal (|w - u| ^ (-1 / 2 : ℝ)) := by
        simp_rw [abs_sub_comm u]
        apply lintegral_mono_set
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    _ = _ := by
        rw [icc_formula (by norm_num) (by linarith) (by linarith), sub_sub_cancel,
          add_sub_cancel_left, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring

noncomputable def Xi (s' t' : ℝ) (p : ℝ × ℝ) (u : ℝ) : ENNReal :=
  ∫⁻ w in Icc 0 s', mg t' p.2 w * ENNReal.ofReal (|u - w| ^ p.1)

theorem Xi_dom {s' t' T u : ℝ} {p : ℝ × ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s') (hsT : s' ≤ T)
    (htT : t' ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ T)
    (hp : -1 < p.2 ∧ p.2 ≤ 0 ∧ |p.1| ≤ 1 / 2) :
    ∀ w ∈ Icc 0 s', mg t' p.2 w * ENNReal.ofReal (|u - w| ^ p.1) ≤
      ENNReal.ofReal (2 * T) * (ENNReal.ofReal (|u - w| ^ (-1 / 2 : ℝ)) + ENNReal.ofReal T) := by
  intro w hw
  apply mul_le_mul'
  · refine (mg_le hp.1 htT hw.1 (le_trans hw.2 hsT)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have : T ^ (p.2 + 1) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT (by linarith [hp.2.1])
    rw [Real.rpow_one] at this
    linarith
  · rw [← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    apply rpow_small (abs_nonneg _) _ hT hp.2.2
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]

theorem dom_int {s' T u : ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s') (hsT : s' ≤ T) (hu0 : 0 ≤ u)
    (huT : u ≤ T) :
    ∫⁻ w in Icc 0 s', ENNReal.ofReal (2 * T) *
        (ENNReal.ofReal (|u - w| ^ (-1 / 2 : ℝ)) + ENNReal.ofReal T) ≤
      ENNReal.ofReal (2 * T) * (ENNReal.ofReal (4 * T ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal T * ENNReal.ofReal s') := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr ENNReal.ofReal (2 * T) * ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
  gcongr
  exact half_int hs hsT hu0 huT

theorem Xi_le {s' t' T u : ℝ} {p : ℝ × ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s') (hsT : s' ≤ T)
    (htT : t' ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ T)
    (hp : -1 < p.2 ∧ p.2 ≤ 0 ∧ |p.1| ≤ 1 / 2) :
    Xi s' t' p u ≤ ENNReal.ofReal (2 * T) * (ENNReal.ofReal (4 * T ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal T * ENNReal.ofReal s') := by
  refine le_trans ?_ (dom_int hT hs hsT hu0 huT)
  unfold Xi
  apply setLIntegral_mono (by fun_prop)
  exact Xi_dom hT hs hsT htT hu0 huT hp

theorem Xi_lim {s' t' T u : ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s') (hsT : s' ≤ T) (ht : 0 ≤ t')
    (htT : t' ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ T) :
    Tendsto (fun p => Xi s' t' p u) L (𝓝 (2 * ENNReal.ofReal (min s' t'))) := by
  rw [← int_indicator hs ht]
  unfold Xi
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun w => ENNReal.ofReal (2 * T) *
      (ENNReal.ofReal (|u - w| ^ (-1 / 2 : ℝ)) + ENNReal.ofReal T))
    (Eventually.of_forall fun p => (mg_meas t' p.2).mul (by fun_prop)) ?_ ?_ ?_
  · filter_upwards [L_ev] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    exact Xi_dom hT hs hsT htT hu0 huT hp w hw
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩))
      (dom_int hT hs hsT hu0 huT)
  · refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [ae_ne_real 0, ae_ne_real t', ae_ne_real u] with w h1 h2 h3 hw
    have hm := mg_lim (lt_of_le_of_ne hw.1 (Ne.symm h1)) h2 ht
    have hpos : 0 < |u - w| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h3))
    have hr : Tendsto (fun p : ℝ × ℝ => ENNReal.ofReal (|u - w| ^ p.1)) L (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow hpos.ne').tendsto.comp L_fst)
      rw [Real.rpow_zero] at this
      have := ENNReal.tendsto_ofReal this
      rw [ENNReal.ofReal_one] at this
      exact this
    have := ENNReal.Tendsto.mul hm (Or.inr ENNReal.one_ne_top) hr
      (Or.inr (by unfold indicator; split_ifs <;> simp))
    rw [mul_one] at this
    exact this

theorem J_lim {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t') :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ u in Icc 0 s, mg t p.2 u * Xi s' t' p u) L
      (𝓝 (2 * ENNReal.ofReal (min s t) * (2 * ENNReal.ofReal (min s' t')))) := by
  set T := max (max (max s t) (max s' t')) 1 with hTdef
  have hT : 1 ≤ T := le_max_right _ _
  have hsT : s ≤ T := le_trans (le_trans (le_max_left s t) (le_max_left _ _)) (le_max_left _ 1)
  have htT : t ≤ T := le_trans (le_trans (le_max_right s t) (le_max_left _ _)) (le_max_left _ 1)
  have hs'T : s' ≤ T :=
    le_trans (le_trans (le_max_left s' t') (le_max_right _ _)) (le_max_left _ 1)
  have ht'T : t' ≤ T :=
    le_trans (le_trans (le_max_right s' t') (le_max_right _ _)) (le_max_left _ 1)
  rw [← int_indicator hs ht, ← lintegral_mul_const _ (measurable_const.indicator measurableSet_Iio)]
  refine dct_box (ENNReal.ofReal (2 * T) * (ENNReal.ofReal (2 * T) *
      (ENNReal.ofReal (4 * T ^ (1 / 2 : ℝ)) + ENNReal.ofReal T * ENNReal.ofReal s')))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩))) ?_ ?_ ?_
  · refine Eventually.of_forall fun p => (mg_meas t p.2).mul ?_
    unfold Xi
    have : Measurable (fun z : ℝ × ℝ => mg t' p.2 z.2 * ENNReal.ofReal (|z.1 - z.2| ^ p.1)) :=
      ((mg_meas t' p.2).comp measurable_snd).mul (by fun_prop)
    exact this.lintegral_prod_right'
  · filter_upwards [L_ev] with p hp
    intro u hu
    apply mul_le_mul'
    · refine (mg_le hp.1 htT hu.1 (le_trans hu.2 hsT)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have : T ^ (p.2 + 1) ≤ T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT (by linarith [hp.2.1])
      rw [Real.rpow_one] at this
      linarith
    · exact Xi_le hT hs' hs'T ht'T hu.1 (le_trans hu.2 hsT) hp
  · filter_upwards [ae_ne_real 0, ae_ne_real t] with u h1 h2 hu
    have hm := mg_lim (lt_of_le_of_ne hu.1 (Ne.symm h1)) h2 ht
    have hx := Xi_lim hT hs' hs'T ht' ht'T hu.1 (le_trans hu.2 hsT)
    exact ENNReal.Tendsto.mul hm (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)) hx
      (Or.inr (by unfold indicator; split_ifs <;> simp))



theorem lintegral_pi_prod {N : ℕ} (f : Fin N → (ℝ × ℝ) → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ r : Fin N → ℝ × ℝ, ∏ i, f i (r i) = ∏ i, ∫⁻ z, f i z := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [show (univ : Set (Fin 0 → ℝ × ℝ)) = Set.pi univ (fun _ => univ) by simp, MeasureTheory.volume_pi_pi]
    simp
  | succ N ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ × ℝ) 0).symm
    have := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun r : Fin (N + 1) → ℝ × ℝ => ∏ i, f i (r i))
    rw [← this]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.cons_zero, cast_eq]
    rw [show (volume : Measure ((ℝ × ℝ) × (Fin N → ℝ × ℝ))) = volume.prod volume from rfl]
    rw [lintegral_prod_mul (f := f 0) (g := fun r : Fin N → ℝ × ℝ => ∏ i, f i.succ (r i)) (hf 0).aemeasurable]
    · rw [ih (fun i => f i.succ) (fun i => hf _)]
    · exact (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable

theorem decomp {N : ℕ} (g : Fin (N + 2) → ℝ × ℝ → ENNReal) (hg : ∀ i, Measurable (g i))
    (h : ℝ × ℝ → ℝ × ℝ → ENNReal) (hh : Measurable (Function.uncurry h))
    (k : Fin (N + 2)) (j' : Fin (N + 1)) :
    ∫⁻ q : Fin (N + 2) → ℝ × ℝ, (∏ i, g i (q i)) * h (q k) (q (k.succAbove j')) =
      (∫⁻ u, ∫⁻ w, g k u * g (k.succAbove j') w * h u w) *
        ∏ l, ∫⁻ z, g (k.succAbove (j'.succAbove l)) z := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 2) => ℝ × ℝ) k).symm
  have e1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun q : Fin (N + 2) → ℝ × ℝ => (∏ i, g i (q i)) * h (q k) (q (k.succAbove j')))
  rw [← e1]
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [show (volume : Measure ((ℝ × ℝ) × (Fin (N + 1) → ℝ × ℝ))) = volume.prod volume from rfl]
  have hmeasG : ∀ (G : Fin (N + 1) → ℝ × ℝ → ENNReal), (∀ i, Measurable (G i)) →
      Measurable (fun r : Fin (N + 1) → ℝ × ℝ => ∏ i, G i (r i)) := fun G hG =>
    Finset.measurable_prod _ fun i _ => (hG i).comp (measurable_pi_apply i)
  rw [lintegral_prod]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.mul
    · exact ((hg k).comp measurable_fst).mul
        ((hmeasG _ fun i => hg _).comp measurable_snd)
    · exact hh.comp ((measurable_fst).prodMk ((measurable_pi_apply j').comp measurable_snd))
  -- inner integral
  have inner : ∀ u : ℝ × ℝ,
      ∫⁻ r : Fin (N + 1) → ℝ × ℝ, g k u * (∏ i, g (k.succAbove i) (r i)) * h u (r j') =
        (∫⁻ w, g k u * g (k.succAbove j') w * h u w) *
          ∏ l, ∫⁻ z, g (k.succAbove (j'.succAbove l)) z := by
    intro u
    have hmp2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ × ℝ) j').symm
    have e2 := hmp2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun r : Fin (N + 1) → ℝ × ℝ => g k u * (∏ i, g (k.succAbove i) (r i)) * h u (r j'))
    rw [← e2]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.prod_univ_succAbove _ j', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [show (volume : Measure ((ℝ × ℝ) × (Fin N → ℝ × ℝ))) = volume.prod volume from rfl]
    have : ∀ z : (ℝ × ℝ) × (Fin N → ℝ × ℝ),
        g k u * (g (k.succAbove j') z.1 * ∏ l, g (k.succAbove (j'.succAbove l)) (z.2 l)) *
          h u z.1 =
        (g k u * g (k.succAbove j') z.1 * h u z.1) *
          ∏ l, g (k.succAbove (j'.succAbove l)) (z.2 l) := by
      intro z; ring
    simp_rw [this]
    rw [lintegral_prod_mul (f := fun w : ℝ × ℝ => g k u * g (k.succAbove j') w * h u w)
      (g := fun s : Fin N → ℝ × ℝ => ∏ l, g (k.succAbove (j'.succAbove l)) (s l))]
    · rw [lintegral_pi_prod _ fun l => hg _]
    · exact (((measurable_const.mul (hg _)).mul
        (hh.comp (measurable_const.prodMk measurable_id)))).aemeasurable
    · exact (Finset.measurable_prod _ fun i _ =>
        (hg _).comp (measurable_pi_apply i)).aemeasurable
  simp_rw [inner]
  rw [lintegral_mul_const]
  exact Measurable.lintegral_prod_right'
    (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => g k z.1 * g (k.succAbove j') z.2 * h z.1 z.2) <| ((hg k).comp measurable_fst).mul ((hg _).comp measurable_snd) |>.mul hh


noncomputable def mgi (r b v w : ℝ) : ENNReal :=
  (Icc 0 r).indicator (fun w => ENNReal.ofReal ((b + 1) * |w - v| ^ b)) w

noncomputable def gp (s r b : ℝ) (u : ℝ × ℝ) : ENNReal :=
  (Icc 0 s).indicator (fun v => mgi r b v u.2) u.1

theorem gp_meas (s r b : ℝ) : Measurable (gp s r b) := by
  unfold gp mgi indicator
  refine Measurable.ite (measurable_fst measurableSet_Icc) ?_ measurable_const
  refine Measurable.ite (measurable_snd measurableSet_Icc) ?_ measurable_const
  fun_prop

theorem gp_int_snd (s r b u1 : ℝ) :
    ∫⁻ u2, gp s r b (u1, u2) = (Icc 0 s).indicator (fun v => mg r b v) u1 := by
  unfold gp
  by_cases h : u1 ∈ Icc 0 s
  · simp only [indicator_of_mem h]
    unfold mgi
    rw [lintegral_indicator measurableSet_Icc]
    rfl
  · simp only [indicator_of_notMem h, lintegral_const, zero_mul]

theorem gp_int_fst (s r b w2 : ℝ) :
    ∫⁻ w1, gp s r b (w1, w2) = (Icc 0 r).indicator (fun w => mg s b w) w2 := by
  by_cases h : w2 ∈ Icc 0 r
  · rw [indicator_of_mem h]
    have : ∀ w1, gp s r b (w1, w2) =
        (Icc 0 s).indicator (fun w1 => ENNReal.ofReal ((b + 1) * |w1 - w2| ^ b)) w1 := by
      intro w1
      unfold gp mgi
      by_cases h1 : w1 ∈ Icc 0 s
      · rw [indicator_of_mem h1, indicator_of_mem h1, indicator_of_mem h, abs_sub_comm]
      · rw [indicator_of_notMem h1, indicator_of_notMem h1]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Icc]
    rfl
  · have : ∀ w1, gp s r b (w1, w2) = 0 := by
      intro w1
      unfold gp mgi
      by_cases h1 : w1 ∈ Icc 0 s
      · rw [indicator_of_mem h1, indicator_of_notMem h]
      · rw [indicator_of_notMem h1]
    simp_rw [this, indicator_of_notMem h, lintegral_const, zero_mul]

theorem P_conv (s r b : ℝ) : ∫⁻ u : ℝ × ℝ, gp s r b u = ∫⁻ v in Icc 0 s, mg r b v := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod _ (gp_meas s r b).aemeasurable]
  simp_rw [gp_int_snd]
  rw [lintegral_indicator measurableSet_Icc]

theorem Xi_meas (s' t' : ℝ) (p : ℝ × ℝ) : Measurable (fun u => Xi s' t' p u) := by
  unfold Xi
  have : Measurable (fun z : ℝ × ℝ => mg t' p.2 z.2 * ENNReal.ofReal (|z.1 - z.2| ^ p.1)) :=
    ((mg_meas t' p.2).comp measurable_snd).mul (by fun_prop)
  exact this.lintegral_prod_right'

theorem J_conv (s r s' r' : ℝ) (p : ℝ × ℝ) :
    ∫⁻ u : ℝ × ℝ, ∫⁻ w : ℝ × ℝ, gp s r p.2 u * gp s' r' p.2 w *
        ENNReal.ofReal (|u.1 - w.2| ^ p.1) =
      ∫⁻ u1 in Icc 0 s, mg r p.2 u1 * Xi r' s' p u1 := by
  have hH : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (|z.1 - z.2| ^ p.1)) := by fun_prop
  have inner : ∀ u1 : ℝ, ∫⁻ w : ℝ × ℝ, gp s' r' p.2 w * ENNReal.ofReal (|u1 - w.2| ^ p.1) =
      Xi r' s' p u1 := by
    intro u1
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod (fun w : ℝ × ℝ => gp s' r' p.2 w * ENNReal.ofReal (|u1 - w.2| ^ p.1))
        ((gp_meas s' r' p.2).mul (hH.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
    rw [lintegral_lintegral_swap (f := fun w1 w2 => gp s' r' p.2 (w1, w2) *
        ENNReal.ofReal (|u1 - (w1, w2).2| ^ p.1))
      ((gp_meas s' r' p.2).mul (hH.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
    have : ∀ w2 : ℝ, ∫⁻ w1, gp s' r' p.2 (w1, w2) * ENNReal.ofReal (|u1 - w2| ^ p.1) =
        (Icc 0 r').indicator (fun w => mg s' p.2 w * ENNReal.ofReal (|u1 - w| ^ p.1)) w2 := by
      intro w2
      rw [lintegral_mul_const _ (f := fun w1 => gp s' r' p.2 (w1, w2))
        ((gp_meas s' r' p.2).comp (measurable_id.prodMk measurable_const)),
        gp_int_fst]
      unfold indicator; split_ifs <;> simp
    simp only [this]
    rw [lintegral_indicator measurableSet_Icc]
    rfl
  have step1 : ∀ u : ℝ × ℝ, ∫⁻ w : ℝ × ℝ, gp s r p.2 u * gp s' r' p.2 w *
      ENNReal.ofReal (|u.1 - w.2| ^ p.1) = gp s r p.2 u * Xi r' s' p u.1 := by
    intro u
    rw [← inner u.1, ← lintegral_const_mul]
    · congr 1; ext w; ring
    · exact (gp_meas s' r' p.2).mul (hH.comp (measurable_const.prodMk measurable_snd))
  simp_rw [step1]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod (fun u : ℝ × ℝ => gp s r p.2 u * Xi r' s' p u.1)
      ((gp_meas s r p.2).mul ((Xi_meas r' s' p).comp measurable_fst)).aemeasurable]
  have : ∀ u1 : ℝ, ∫⁻ u2, gp s r p.2 (u1, u2) * Xi r' s' p (u1, u2).1 =
      (Icc 0 s).indicator (fun v => mg r p.2 v * Xi r' s' p v) u1 := by
    intro u1
    simp only
    rw [lintegral_mul_const _ (f := fun u2 => gp s r p.2 (u1, u2))
      ((gp_meas s r p.2).comp (measurable_const.prodMk measurable_id)),
      gp_int_snd]
    unfold indicator; split_ifs <;> simp
  simp only [this]
  rw [lintegral_indicator measurableSet_Icc]

theorem PsiPair_lim {N : ℕ} (s r : Fin (N + 2) → ℝ) (hs : ∀ j, 0 ≤ s j) (hr : ∀ j, 0 ≤ r j)
    (k : Fin (N + 2)) (j' : Fin (N + 1)) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ q : Fin (N + 2) → ℝ × ℝ,
        (∏ j, gp (s j) (r j) p.2 (q j)) *
          ENNReal.ofReal (|(q k).1 - (q (k.succAbove j')).2| ^ p.1)) L
      (𝓝 (∏ j, 2 * ENNReal.ofReal (min (s j) (r j)))) := by
  have e : ∀ p : ℝ × ℝ, ∫⁻ q : Fin (N + 2) → ℝ × ℝ,
        (∏ j, gp (s j) (r j) p.2 (q j)) *
          ENNReal.ofReal (|(q k).1 - (q (k.succAbove j')).2| ^ p.1) =
      (∫⁻ u1 in Icc 0 (s k), mg (r k) p.2 u1 * Xi (r (k.succAbove j')) (s (k.succAbove j')) p u1) *
        ∏ l, ∫⁻ v in Icc 0 (s (k.succAbove (j'.succAbove l))),
          mg (r (k.succAbove (j'.succAbove l))) p.2 v := by
    intro p
    rw [decomp (fun j => gp (s j) (r j) p.2) (fun j => gp_meas _ _ _)
      (fun u w => ENNReal.ofReal (|u.1 - w.2| ^ p.1)) (by fun_prop) k j']
    rw [J_conv]
    simp_rw [P_conv]
  simp_rw [e]
  rw [Fin.prod_univ_succAbove _ k, Fin.prod_univ_succAbove _ j', ← mul_assoc]
  refine ENNReal.Tendsto.mul ?_ (Or.inr ?_) ?_ (Or.inr ?_)
  · have := J_lim (hs k) (hr k) (hr (k.succAbove j')) (hs (k.succAbove j'))
    rw [min_comm (r (k.succAbove j'))] at this
    exact this
  · exact ENNReal.prod_ne_top (fun l _ => ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
  · exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun l _ => P_lim (hs _) (hr _))
      (fun l _ => ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)


def eqv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) where
  toFun := Sum.elim (fun j => ⟨2 * j.val, by have := j.isLt; omega⟩)
    (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
  invFun := fun i => if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by have := i.isLt; omega⟩
    else Sum.inr ⟨i.val / 2, by have := i.isLt; omega⟩
  left_inv := by
    intro z
    rcases z with j | j
    · have h : (2 * j.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, Fin.val_mk, h, if_true, Sum.inl.injEq, Fin.ext_iff]
      omega
    · have h : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, Fin.val_mk, h, if_false, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv := by
    intro i
    by_cases h : i.val % 2 = 0
    · simp only [h, if_true, Sum.elim_inl, Fin.ext_iff]
      omega
    · simp only [h, if_false, Sum.elim_inr, Fin.ext_iff]
      omega

theorem eqv_inl (n : ℕ) (j : Fin n) : ((eqv n) (Sum.inl j)).val = 2 * j.val := rfl
theorem eqv_inr (n : ℕ) (j : Fin n) : ((eqv n) (Sum.inr j)).val = 2 * j.val + 1 := rfl

noncomputable def pairEquiv (n : ℕ) : (Fin (n + n) → ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) => ℝ) (eqv n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm

theorem pairEquiv_apply (n : ℕ) (x : Fin (n + n) → ℝ) (j : Fin n) :
    pairEquiv n x j = (x (eqv n (Sum.inl j)), x (eqv n (Sum.inr j))) := by
  rfl

theorem pairEquiv_mp (n : ℕ) : MeasurePreserving (pairEquiv n) volume volume := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + n) => ℝ) (eqv n)).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)
  have h3 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  exact h3.comp (h2.comp h1)

def prv {n : ℕ} (hn : 0 < n) (j : Fin n) : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩

theorem prod_range_double (M : ℕ) (F : ℕ → ℝ) :
    ∏ i ∈ Finset.range (M + M), F i = ∏ j ∈ Finset.range M, (F (2 * j) * F (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show M + 1 + (M + 1) = M + M + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]
    congr 3 <;> omega

theorem coord_eq {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin (n + n)) :
    OMA.S_mo_173212.coord x i.val = x i := by
  unfold OMA.S_mo_173212.coord
  rw [dif_pos i.isLt]

theorem integrand_eq {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin (n + n) → ℝ) :
    OMA.S_mo_173212.integrand (n + n) a b x =
      (∏ j : Fin n, |x (eqv n (Sum.inl j)) - x (eqv n (Sum.inr (prv hn j)))| ^ a) *
        ∏ j : Fin n, |x (eqv n (Sum.inr j)) - x (eqv n (Sum.inl j))| ^ b := by
  unfold OMA.S_mo_173212.integrand
  rw [prod_range_double, ← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  have h1 : (2 * j.val) % 2 = 0 := by omega
  have h2 : (2 * j.val + 1) % 2 ≠ 0 := by omega
  rw [if_pos h1, if_neg h2]
  have hA : (2 * j.val + (n + n) - 1) % (n + n) = (eqv n (Sum.inr (prv hn j))).val := by
    rw [eqv_inr]
    unfold prv
    simp only
    have hj := j.isLt
    rcases Nat.eq_zero_or_pos j.val with h | h
    · rw [h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 * j.val + (n + n) - 1 = (2 * j.val - 1) + (n + n) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show j.val + n - 1 = (j.val - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hB : (2 * j.val + 1 + (n + n) - 1) % (n + n) = (eqv n (Sum.inl j)).val := by
    rw [eqv_inl, show 2 * j.val + 1 + (n + n) - 1 = 2 * j.val + (n + n) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  rw [hA, hB, show 2 * j.val + 1 = (eqv n (Sum.inr j)).val from rfl,
    show 2 * j.val = (eqv n (Sum.inl j)).val from rfl, ]
  simp only [coord_eq]

theorem C_eq {n : ℕ} (t : Fin (n + n) → ℝ) :
    OMA.S_mo_173212.C t =
      ∏ j : Fin n, 2 * min (t (eqv n (Sum.inl j))) (t (eqv n (Sum.inr j))) := by
  unfold OMA.S_mo_173212.C
  rw [show (n + n) / 2 = n by omega, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  rw [show 2 * j.val + 1 = (eqv n (Sum.inr j)).val from rfl,
    show 2 * j.val = (eqv n (Sum.inl j)).val from rfl, coord_eq, coord_eq]
  rcases le_total (t (eqv n (Sum.inl j))) (t (eqv n (Sum.inr j))) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

def box {m : ℕ} (t : Fin m → ℝ) : Set (Fin m → ℝ) := Set.univ.pi (fun i => Icc 0 (t i))

theorem box_meas {m : ℕ} (t : Fin m → ℝ) : MeasurableSet (box t) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

noncomputable def Gt (n : ℕ) (b : ℝ) (x : Fin (n + n) → ℝ) : ℝ :=
  ∏ j : Fin n, |x (eqv n (Sum.inr j)) - x (eqv n (Sum.inl j))| ^ b

noncomputable def ya {n : ℕ} (hn : 0 < n) (j : Fin n) (x : Fin (n + n) → ℝ) : ℝ :=
  |x (eqv n (Sum.inl j)) - x (eqv n (Sum.inr (prv hn j)))|

noncomputable def psi {n : ℕ} (hn : 0 < n) (t : Fin (n + n) → ℝ) (c b : ℝ) (k : Fin n)
    (x : Fin (n + n) → ℝ) : ENNReal :=
  (box t).indicator (fun x => ENNReal.ofReal ((b + 1) ^ n * Gt n b x * ya hn k x ^ c)) x

theorem Gt_nonneg (n : ℕ) (b : ℝ) (x : Fin (n + n) → ℝ) : 0 ≤ Gt n b x :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem psi_meas {n : ℕ} (hn : 0 < n) (t : Fin (n + n) → ℝ) (c b : ℝ) (k : Fin n) :
    Measurable (psi hn t c b k) := by
  unfold psi
  refine Measurable.indicator ?_ (box_meas t)
  unfold Gt ya
  fun_prop

theorem psi_eq {n : ℕ} (hn : 0 < n) (t : Fin (n + n) → ℝ) (c b : ℝ) (hb : -1 < b) (k : Fin n)
    (x : Fin (n + n) → ℝ) :
    psi hn t c b k x = (∏ j, gp (t (eqv n (Sum.inl j))) (t (eqv n (Sum.inr j))) b
        (pairEquiv n x j)) *
      ENNReal.ofReal (|(pairEquiv n x k).1 - (pairEquiv n x (prv hn k)).2| ^ c) := by
  simp only [pairEquiv_apply]
  unfold psi
  by_cases hx : x ∈ box t
  · rw [indicator_of_mem hx]
    have hg : ∀ j, gp (t (eqv n (Sum.inl j))) (t (eqv n (Sum.inr j))) b
        (x (eqv n (Sum.inl j)), x (eqv n (Sum.inr j))) =
        ENNReal.ofReal ((b + 1) * |x (eqv n (Sum.inr j)) - x (eqv n (Sum.inl j))| ^ b) := by
      intro j
      unfold gp mgi
      rw [indicator_of_mem (hx (eqv n (Sum.inl j)) (mem_univ _)),
        indicator_of_mem (hx (eqv n (Sum.inr j)) (mem_univ _))]
    simp only [hg]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
        mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ =>
        mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold Gt ya
    ring
  · rw [indicator_of_notMem hx]
    have hx' : ∃ i, x i ∉ Icc 0 (t i) := by
      by_contra hcon
      push Not at hcon
      exact hx (fun i _ => hcon i)
    obtain ⟨i, hi⟩ := hx'
    have : ∃ j, gp (t (eqv n (Sum.inl j))) (t (eqv n (Sum.inr j))) b
        (x (eqv n (Sum.inl j)), x (eqv n (Sum.inr j))) = 0 := by
      rcases h : (eqv n).symm i with j | j
      · have hi' : eqv n (Sum.inl j) = i := by rw [← h]; simp
        refine ⟨j, ?_⟩
        unfold gp
        rw [indicator_of_notMem]
        rw [hi']; exact hi
      · have hi' : eqv n (Sum.inr j) = i := by rw [← h]; simp
        refine ⟨j, ?_⟩
        unfold gp mgi
        by_cases h1 : x (eqv n (Sum.inl j)) ∈ Icc 0 (t (eqv n (Sum.inl j)))
        · rw [indicator_of_mem h1, indicator_of_notMem]
          rw [hi']; exact hi
        · rw [indicator_of_notMem h1]
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]

theorem prv_ne {N : ℕ} (k : Fin (N + 2)) : prv (by omega : 0 < N + 2) k ≠ k := by
  intro h
  have h2 := congrArg Fin.val h
  unfold prv at h2
  simp only at h2
  have hk := k.isLt
  rcases Nat.eq_zero_or_pos k.val with h0 | h0
  · rw [h0, Nat.mod_eq_of_lt (by omega)] at h2; omega
  · rw [show k.val + (N + 2) - 1 = (k.val - 1) + (N + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h2
    omega

theorem Psi_lim {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht : ∀ i, 0 ≤ t i) (k : Fin (N + 2)) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ x, psi (by omega : 0 < N + 2) t p.1 p.2 k x) L
      (𝓝 (∏ j, 2 * ENNReal.ofReal
        (min (t (eqv (N + 2) (Sum.inl j))) (t (eqv (N + 2) (Sum.inr j)))))) := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (prv_ne k)
  have := PsiPair_lim (fun j => t (eqv (N + 2) (Sum.inl j))) (fun j => t (eqv (N + 2) (Sum.inr j)))
    (fun j => ht _) (fun j => ht _) k j'
  refine this.congr' ?_
  filter_upwards [L_ev] with p hp
  have e := (pairEquiv_mp (N + 2)).lintegral_comp_emb (pairEquiv (N + 2)).measurableEmbedding
    (fun q : Fin (N + 2) → ℝ × ℝ => (∏ j, gp (t (eqv (N + 2) (Sum.inl j)))
        (t (eqv (N + 2) (Sum.inr j))) p.2 (q j)) *
      ENNReal.ofReal (|(q k).1 - (q (k.succAbove j')).2| ^ p.1))
  refine e.symm.trans ?_
  apply lintegral_congr
  intro x
  rw [psi_eq _ t p.1 p.2 hp.1 k x, hj']

theorem map_L (κ : ℝ) : Tendsto (fun p : ℝ × ℝ => (κ * p.1, p.2)) L L := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have : Tendsto (fun p : ℝ × ℝ => (κ * p.1, p.2)) (𝓝 ((0 : ℝ), (-1 : ℝ)))
        (𝓝 (κ * 0, -1)) :=
      ((continuous_const.mul continuous_fst).prodMk continuous_snd).tendsto _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact hp

theorem W1 {ι : Type*} (s : Finset ι) (z : ι → ℝ) (h : ∀ j ∈ s, 0 ≤ z j ∧ z j ≤ 1) :
    1 - (s.card : ℝ) + ∑ j ∈ s, z j ≤ ∏ j ∈ s, z j ∧ ∏ j ∈ s, z j ≤ 1 ∧
      0 ≤ ∏ j ∈ s, z j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ha := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.card_insert_of_notMem has]
    obtain ⟨i1, i2, i3⟩ := ih'
    refine ⟨?_, ?_, mul_nonneg ha.1 i3⟩
    · push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 i2)]
    · nlinarith

theorem W2 {ι : Type*} (s : Finset ι) (z : ι → ℝ) (h : ∀ j ∈ s, 1 ≤ z j) :
    1 - (s.card : ℝ) + ∑ j ∈ s, z j ≤ ∏ j ∈ s, z j ∧ 1 ≤ ∏ j ∈ s, z j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ha := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.card_insert_of_notMem has]
    obtain ⟨i1, i2⟩ := ih'
    refine ⟨?_, ?_⟩
    · push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 i2)]
    · nlinarith

theorem UB {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (a : ℝ) :
    ∏ j, y j ^ a ≤ ∑ j, (1 / (n : ℝ)) * y j ^ ((n : ℝ) * a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => 1 / (n : ℝ)) (fun j => y j ^ ((n : ℝ) * a)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun j _ => Real.rpow_nonneg (hy j) _)
  convert this using 2 with j
  rw [← Real.rpow_mul (hy j)]
  congr 1
  field_simp

theorem LB {n : ℕ} (y : Fin n → ℝ) (T : ℝ) (hT : 0 < T) (hy : ∀ j, 0 < y j)
    (hyT : ∀ j, y j ≤ T) (a : ℝ) :
    T ^ (((n : ℝ) - 1) * a) * ∑ j, y j ^ a ≤ ∏ j, y j ^ a + ((n : ℝ) - 1) * T ^ ((n : ℝ) * a) := by
  set z : Fin n → ℝ := fun j => (y j / T) ^ a with hz
  have hW : 1 - (n : ℝ) + ∑ j, z j ≤ ∏ j, z j := by
    rcases le_total 0 a with ha | ha
    · have := (W1 Finset.univ z (fun j _ => ⟨Real.rpow_nonneg (div_nonneg (hy j).le hT.le) _,
        Real.rpow_le_one (div_nonneg (hy j).le hT.le) ((div_le_one hT).2 (hyT j)) ha⟩)).1
      simpa using this
    · have := (W2 Finset.univ z (fun j _ => Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (div_pos (hy j) hT) ((div_le_one hT).2 (hyT j)) ha)).1
      simpa using this
  have hya : ∀ j, y j ^ a = T ^ a * z j := by
    intro j
    rw [hz]
    simp only
    rw [← Real.mul_rpow hT.le (div_nonneg (hy j).le hT.le), mul_div_cancel₀ _ hT.ne']
  have hprod : ∏ j, y j ^ a = T ^ ((n : ℝ) * a) * ∏ j, z j := by
    simp_rw [hya]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul hT.le, mul_comm a]
  have hsum : ∑ j, y j ^ a = T ^ a * ∑ j, z j := by
    simp_rw [hya]
    rw [Finset.mul_sum]
  rw [hprod, hsum, ← mul_assoc, ← Real.rpow_add hT,
    show ((n : ℝ) - 1) * a + a = (n : ℝ) * a by ring]
  have hTp : 0 < T ^ ((n : ℝ) * a) := Real.rpow_pos_of_pos hT _
  nlinarith


theorem integrand_nonneg (m : ℕ) (a b : ℝ) (x : Fin m → ℝ) :
    0 ≤ OMA.S_mo_173212.integrand m a b x :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem coord_meas {m : ℕ} (k : ℕ) :
    Measurable (fun x : Fin m → ℝ => OMA.S_mo_173212.coord x k) := by
  unfold OMA.S_mo_173212.coord
  by_cases h : k < m
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

theorem integrand_meas (m : ℕ) (a b : ℝ) : Measurable (OMA.S_mo_173212.integrand m a b) := by
  unfold OMA.S_mo_173212.integrand
  exact Finset.measurable_prod _ fun j _ =>
    (((coord_meas j).sub (coord_meas _)).abs).pow_const _

noncomputable def Ifun (n : ℕ) (t : Fin (n + n) → ℝ) (p : ℝ × ℝ) (x : Fin (n + n) → ℝ) :
    ENNReal :=
  (box t).indicator
    (fun x => ENNReal.ofReal ((p.2 + 1) ^ n * OMA.S_mo_173212.integrand (n + n) p.1 p.2 x)) x

theorem Ifun_meas (n : ℕ) (t : Fin (n + n) → ℝ) (p : ℝ × ℝ) : Measurable (Ifun n t p) := by
  unfold Ifun
  exact Measurable.indicator
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (integrand_meas _ _ _))) (box_meas t)

theorem f_eq (n : ℕ) (t : Fin (n + n) → ℝ) (a b : ℝ) (hb : -1 < b) :
    (b + 1) ^ n * OMA.S_mo_173212.f (n + n) a b t = (∫⁻ x, Ifun n t (a, b) x).toReal := by
  unfold OMA.S_mo_173212.f
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => integrand_nonneg _ _ _ x)
    (integrand_meas _ _ _).aestronglyMeasurable]
  unfold Ifun
  rw [lintegral_indicator (box_meas t)]
  have hK : 0 ≤ (b + 1) ^ n := pow_nonneg (by linarith) n
  rw [← ENNReal.toReal_ofReal hK, ← ENNReal.toReal_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hK]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul hK]

theorem ae_coord_ne {m : ℕ} {i i' : Fin m} (h : i ≠ i') :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), x i ≠ x i' := by
  let S : Submodule ℝ (Fin m → ℝ) :=
    LinearMap.ker ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj i')
  have hS : S ≠ ⊤ := by
    intro hS
    have : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ S := hS ▸ Submodule.mem_top
    simp [S, Pi.single_apply, h.symm] at this
  have h0 := Measure.addHaar_submodule volume S hS
  rw [ae_iff]
  apply measure_mono_null _ h0
  intro x hx
  simp only [mem_setOf_eq, not_not] at hx
  show x ∈ S
  simp [S, hx]

theorem ae_ya_ne {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂(volume : Measure (Fin (n + n) → ℝ)), ∀ j, ya hn j x ≠ 0 := by
  rw [ae_all_iff]
  intro j
  have hne : eqv n (Sum.inl j) ≠ eqv n (Sum.inr (prv hn j)) := by
    intro h
    have := congrArg Fin.val h
    rw [eqv_inl, eqv_inr] at this
    omega
  filter_upwards [ae_coord_ne hne] with x hx
  unfold ya
  exact abs_ne_zero.2 (sub_ne_zero.2 hx)

theorem upper_pt {n : ℕ} (hn : 0 < n) (t : Fin (n + n) → ℝ) (p : ℝ × ℝ) (hp : -1 < p.2)
    (x : Fin (n + n) → ℝ) :
    Ifun n t p x ≤ ∑ j, ENNReal.ofReal (1 / (n : ℝ)) * psi hn t ((n : ℝ) * p.1) p.2 j x := by
  unfold Ifun psi
  by_cases hx : x ∈ box t
  · simp only [indicator_of_mem hx]
    rw [integrand_eq hn]
    have e1 : (∏ j : Fin n, |x (eqv n (Sum.inl j)) - x (eqv n (Sum.inr (prv hn j)))| ^ p.1) =
        ∏ j, ya hn j x ^ p.1 := rfl
    have e2 : (∏ j : Fin n, |x (eqv n (Sum.inr j)) - x (eqv n (Sum.inl j))| ^ p.2) =
        Gt n p.2 x := rfl
    rw [e1, e2]
    have hK : 0 ≤ (p.2 + 1) ^ n * Gt n p.2 x :=
      mul_nonneg (pow_nonneg (by linarith) _) (Gt_nonneg _ _ _)
    have hub := UB hn (fun j => ya hn j x) (fun j => abs_nonneg _) p.1
    calc ENNReal.ofReal ((p.2 + 1) ^ n * ((∏ j, ya hn j x ^ p.1) * Gt n p.2 x))
        = ENNReal.ofReal (((p.2 + 1) ^ n * Gt n p.2 x) * ∏ j, ya hn j x ^ p.1) := by
          congr 1; ring
      _ ≤ ENNReal.ofReal (((p.2 + 1) ^ n * Gt n p.2 x) *
            ∑ j, (1 / (n : ℝ)) * ya hn j x ^ ((n : ℝ) * p.1)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hub hK)
      _ = _ := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          · apply Finset.sum_congr rfl
            intro j _
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
          · intro j _
            exact mul_nonneg hK (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
  · simp only [indicator_of_notMem hx]
    exact bot_le

theorem lower_pt {n : ℕ} (hn : 0 < n) (t : Fin (n + n) → ℝ) (T : ℝ) (hT : 0 < T)
    (hyT : ∀ x ∈ box t, ∀ j, ya hn j x ≤ T) (p : ℝ × ℝ) (hp : -1 < p.2)
    (x : Fin (n + n) → ℝ) (hx0 : ∀ j, ya hn j x ≠ 0) :
    ∑ j, ENNReal.ofReal (T ^ (((n : ℝ) - 1) * p.1)) * psi hn t p.1 p.2 j x ≤
      Ifun n t p x + ENNReal.ofReal (((n : ℝ) - 1) * T ^ ((n : ℝ) * p.1)) *
        psi hn t (0 * p.1) p.2 ⟨0, hn⟩ x := by
  unfold Ifun psi
  by_cases hx : x ∈ box t
  · simp only [indicator_of_mem hx]
    rw [integrand_eq hn]
    have e1 : (∏ j : Fin n, |x (eqv n (Sum.inl j)) - x (eqv n (Sum.inr (prv hn j)))| ^ p.1) =
        ∏ j, ya hn j x ^ p.1 := rfl
    have e2 : (∏ j : Fin n, |x (eqv n (Sum.inr j)) - x (eqv n (Sum.inl j))| ^ p.2) =
        Gt n p.2 x := rfl
    rw [e1, e2, zero_mul, Real.rpow_zero, mul_one]
    have hK : 0 ≤ (p.2 + 1) ^ n * Gt n p.2 x :=
      mul_nonneg (pow_nonneg (by linarith) _) (Gt_nonneg _ _ _)
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlb := LB (fun j => ya hn j x) T hT (fun j => lt_of_le_of_ne (abs_nonneg _) (hx0 j).symm)
      (fun j => hyT x hx j) p.1
    have hTc : 0 ≤ T ^ (((n : ℝ) - 1) * p.1) := Real.rpow_nonneg hT.le _
    have hTn : 0 ≤ ((n : ℝ) - 1) * T ^ ((n : ℝ) * p.1) :=
      mul_nonneg hn1 (Real.rpow_nonneg hT.le _)
    have hprod : 0 ≤ ∏ j, ya hn j x ^ p.1 :=
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    have hs : ∑ j, T ^ (((n : ℝ) - 1) * p.1) * ((p.2 + 1) ^ n * Gt n p.2 x * ya hn j x ^ p.1) =
        ((p.2 + 1) ^ n * Gt n p.2 x) * (T ^ (((n : ℝ) - 1) * p.1) * ∑ j, ya hn j x ^ p.1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc _ = ENNReal.ofReal (∑ j, T ^ (((n : ℝ) - 1) * p.1) *
            ((p.2 + 1) ^ n * Gt n p.2 x * ya hn j x ^ p.1)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (f := fun j => T ^ (((n : ℝ) - 1) * p.1) *
            ((p.2 + 1) ^ n * Gt n p.2 x * ya hn j x ^ p.1)) (fun j _ => mul_nonneg hTc
            (mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)))]
          apply Finset.sum_congr rfl
          intro j _
          rw [ENNReal.ofReal_mul hTc]
      _ ≤ ENNReal.ofReal ((p.2 + 1) ^ n * ((∏ j, ya hn j x ^ p.1) * Gt n p.2 x) +
            ((n : ℝ) - 1) * T ^ ((n : ℝ) * p.1) * ((p.2 + 1) ^ n * Gt n p.2 x)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hs]
          calc ((p.2 + 1) ^ n * Gt n p.2 x) * (T ^ (((n : ℝ) - 1) * p.1) * ∑ j, ya hn j x ^ p.1)
              ≤ ((p.2 + 1) ^ n * Gt n p.2 x) *
                (∏ j, ya hn j x ^ p.1 + ((n : ℝ) - 1) * T ^ ((n : ℝ) * p.1)) :=
                mul_le_mul_of_nonneg_left hlb hK
            _ = _ := by ring
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg (by linarith) _)
              (mul_nonneg hprod (Gt_nonneg _ _ _))) (mul_nonneg hTn hK),
            ENNReal.ofReal_mul hTn]
  · simp only [indicator_of_notMem hx, mul_zero, Finset.sum_const_zero]
    exact bot_le

noncomputable def Lam {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) : ENNReal :=
  ∏ j, 2 * ENNReal.ofReal (min (t (eqv (N + 2) (Sum.inl j))) (t (eqv (N + 2) (Sum.inr j))))

theorem Lam_ne_top {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) : Lam t ≠ ⊤ :=
  ENNReal.prod_ne_top (fun j _ => ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)

theorem Psi_lim' {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht0 : ∀ i, 0 ≤ t i) (k : Fin (N + 2)) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ x, psi (by omega : 0 < N + 2) t p.1 p.2 k x) L (𝓝 (Lam t)) :=
  Psi_lim t ht0 k

theorem Psi_lim_sc {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht0 : ∀ i, 0 ≤ t i)
    (k : Fin (N + 2)) (κ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ x, psi (by omega : 0 < N + 2) t (κ * p.1) p.2 k x) L
      (𝓝 (Lam t)) := by
  have h := Tendsto.comp (Psi_lim' t ht0 k) (map_L κ)
  exact h

theorem coef_lim {T : ℝ} (hT : 0 < T) (c : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ENNReal.ofReal (T ^ (c * p.1))) L (𝓝 1) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => c * p.1) L (𝓝 (c * 0)) := L_fst.const_mul c
  rw [mul_zero] at h1
  have h2 := (Real.continuousAt_const_rpow hT.ne').tendsto.comp h1
  rw [Real.rpow_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_one] at h3
  exact h3

theorem U_lim {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht0 : ∀ i, 0 ≤ t i) :
    Tendsto (fun p : ℝ × ℝ => ∑ j, ENNReal.ofReal (1 / ((N + 2 : ℕ) : ℝ)) *
      ∫⁻ x, psi (by omega : 0 < N + 2) t (((N + 2 : ℕ) : ℝ) * p.1) p.2 j x) L (𝓝 (Lam t)) := by
  have hP1 : ∀ j, Tendsto (fun p : ℝ × ℝ =>
      ∫⁻ x, psi (by omega : 0 < N + 2) t (((N + 2 : ℕ) : ℝ) * p.1) p.2 j x) L (𝓝 (Lam t)) :=
    fun j => Psi_lim_sc t ht0 j _
  have := tendsto_finset_sum Finset.univ (fun j _ =>
    ENNReal.Tendsto.const_mul (hP1 j) (Or.inr (ENNReal.ofReal_ne_top))
      (a := ENNReal.ofReal (1 / ((N + 2 : ℕ) : ℝ))))
  have e : ∑ _j : Fin (N + 2), ENNReal.ofReal (1 / ((N + 2 : ℕ) : ℝ)) * Lam t = Lam t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [show ((N + 2 : ℕ) : ℝ) * (1 / ((N + 2 : ℕ) : ℝ)) = 1 by field_simp, ENNReal.ofReal_one,
      one_mul]
  rw [e] at this
  exact this

theorem Low_lim {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht0 : ∀ i, 0 ≤ t i) {T : ℝ}
    (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ =>
      (∑ j, ENNReal.ofReal (T ^ ((((N + 2 : ℕ) : ℝ) - 1) * p.1)) *
        ∫⁻ x, psi (by omega : 0 < N + 2) t p.1 p.2 j x) -
      ENNReal.ofReal ((((N + 2 : ℕ) : ℝ) - 1) * T ^ (((N + 2 : ℕ) : ℝ) * p.1)) *
        ∫⁻ x, psi (by omega : 0 < N + 2) t (0 * p.1) p.2 ⟨0, by omega⟩ x) L (𝓝 (Lam t)) := by
  have hΛ := Lam_ne_top t
  have hA : Tendsto (fun p : ℝ × ℝ => ∑ j, ENNReal.ofReal (T ^ ((((N + 2 : ℕ) : ℝ) - 1) * p.1)) *
      ∫⁻ x, psi (by omega : 0 < N + 2) t p.1 p.2 j x) L (𝓝 (∑ _j : Fin (N + 2), 1 * Lam t)) :=
    tendsto_finset_sum Finset.univ (fun j _ =>
      ENNReal.Tendsto.mul (coef_lim hT _) (Or.inr hΛ) (Psi_lim' t ht0 j) (Or.inr ENNReal.one_ne_top))
  have hB : Tendsto (fun p : ℝ × ℝ =>
      ENNReal.ofReal ((((N + 2 : ℕ) : ℝ) - 1) * T ^ (((N + 2 : ℕ) : ℝ) * p.1)) *
        ∫⁻ x, psi (by omega : 0 < N + 2) t (0 * p.1) p.2 ⟨0, by omega⟩ x) L
      (𝓝 (ENNReal.ofReal ((((N + 2 : ℕ) : ℝ) - 1) * 1) * Lam t)) := by
    refine ENNReal.Tendsto.mul ?_ (Or.inr hΛ) (Psi_lim_sc t ht0 ⟨0, by omega⟩ 0)
      (Or.inr ENNReal.ofReal_ne_top)
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_mul
    have h1 : Tendsto (fun p : ℝ × ℝ => ((N + 2 : ℕ) : ℝ) * p.1) L
        (𝓝 (((N + 2 : ℕ) : ℝ) * 0)) := L_fst.const_mul _
    rw [mul_zero] at h1
    have h2 := (Real.continuousAt_const_rpow hT.ne').tendsto.comp h1
    rw [Real.rpow_zero] at h2
    exact h2
  have hLow := ENNReal.Tendsto.sub hA hB (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ))
  have hval : (∑ _j : Fin (N + 2), 1 * Lam t) -
      ENNReal.ofReal ((((N + 2 : ℕ) : ℝ) - 1) * 1) * Lam t = Lam t := by
    apply ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ)
    rw [show (((N + 2 : ℕ) : ℝ) - 1) * 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hval] at hLow
  exact hLow

theorem I_lim {N : ℕ} (t : Fin (N + 2 + (N + 2)) → ℝ) (ht0 : ∀ i, 0 ≤ t i) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ x, Ifun (N + 2) t p x) L (𝓝 (Lam t)) := by
  have hn : 0 < N + 2 := by omega
  have hsum : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht0 i
  have hT : 0 < 1 + 2 * ∑ i, t i := by linarith
  have hyT : ∀ x ∈ box t, ∀ j, ya hn j x ≤ 1 + 2 * ∑ i, t i := by
    intro x hx j
    unfold ya
    have h1 := hx (eqv (N + 2) (Sum.inl j)) (mem_univ _)
    have h2 := hx (eqv (N + 2) (Sum.inr (prv hn j))) (mem_univ _)
    have s1 := Finset.single_le_sum (fun i _ => ht0 i) (Finset.mem_univ (eqv (N + 2) (Sum.inl j)))
    have s2 := Finset.single_le_sum (fun i _ => ht0 i)
      (Finset.mem_univ (eqv (N + 2) (Sum.inr (prv hn j))))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Low_lim t ht0 hT) (U_lim t ht0) ?_ ?_
  · filter_upwards [L_ev] with p hp
    apply tsub_le_iff_right.2
    calc ∑ j, ENNReal.ofReal ((1 + 2 * ∑ i, t i) ^ ((((N + 2 : ℕ) : ℝ) - 1) * p.1)) *
          ∫⁻ x, psi hn t p.1 p.2 j x
        = ∫⁻ x, ∑ j, ENNReal.ofReal ((1 + 2 * ∑ i, t i) ^ ((((N + 2 : ℕ) : ℝ) - 1) * p.1)) *
            psi hn t p.1 p.2 j x := by
          rw [lintegral_finset_sum _ (fun j _ => (psi_meas hn t _ _ j).const_mul _)]
          apply Finset.sum_congr rfl
          intro j _
          rw [lintegral_const_mul _ (psi_meas hn t _ _ j)]
      _ ≤ ∫⁻ x, (Ifun (N + 2) t p x +
            ENNReal.ofReal ((((N + 2 : ℕ) : ℝ) - 1) *
              (1 + 2 * ∑ i, t i) ^ (((N + 2 : ℕ) : ℝ) * p.1)) *
              psi hn t (0 * p.1) p.2 ⟨0, hn⟩ x) := by
          apply lintegral_mono_ae
          filter_upwards [ae_ya_ne hn] with x hx
          exact lower_pt hn t _ hT hyT p hp.1 x hx
      _ = _ := by
          rw [lintegral_add_right _ ((psi_meas hn t _ _ _).const_mul _),
            lintegral_const_mul _ (psi_meas hn t _ _ _)]
  · filter_upwards [L_ev] with p hp
    calc ∫⁻ x, Ifun (N + 2) t p x
        ≤ ∫⁻ x, ∑ j, ENNReal.ofReal (1 / ((N + 2 : ℕ) : ℝ)) *
            psi hn t (((N + 2 : ℕ) : ℝ) * p.1) p.2 j x :=
          lintegral_mono (fun x => upper_pt hn t p hp.1 x)
      _ = _ := by
          rw [lintegral_finset_sum _ (fun j _ => (psi_meas hn t _ _ j).const_mul _)]
          apply Finset.sum_congr rfl
          intro j _
          rw [lintegral_const_mul _ (psi_meas hn t _ _ j)]

theorem main_n (N : ℕ) (t : Fin (N + 2 + (N + 2)) → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ (N + 2) * OMA.S_mo_173212.f (N + 2 + (N + 2)) p.1 p.2 t)
      L (𝓝 (OMA.S_mo_173212.C t)) := by
  have ht0 : ∀ i, 0 ≤ t i := fun i => (ht i).le
  have hCnn : 0 ≤ OMA.S_mo_173212.C t := by
    rw [C_eq]
    exact Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (le_min (ht0 _) (ht0 _))
  have hC : ENNReal.ofReal (OMA.S_mo_173212.C t) = Lam t := by
    rw [C_eq, ENNReal.ofReal_prod_of_nonneg (fun j _ =>
      mul_nonneg (by norm_num) (le_min (ht0 _) (ht0 _)))]
    unfold Lam
    apply Finset.prod_congr rfl
    intro j _
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hI := I_lim t ht0
  rw [← hC] at hI
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hI
  rw [ENNReal.toReal_ofReal hCnn] at h2
  refine h2.congr' ?_
  filter_upwards [L_ev] with p hp
  exact (f_eq (N + 2) t p.1 p.2 hp.1).symm

end D9

theorem OMA.solution : type_of% @OMA.S_mo_173212.main := by
  intro m hm hev t ht
  obtain ⟨n, rfl⟩ := hev
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [show (N + 2 + (N + 2)) / 2 = N + 2 by omega]
  exact D9.main_n N t ht
