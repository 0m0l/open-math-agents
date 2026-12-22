import OMAStatements.S_mo_466095
import Mathlib

open Filter Topology

namespace OMA.Sol_mo_466095

open OMA.S_mo_466095

/-- The homomorphism `m ↦ x ^ m` on `Multiplicative ℕ`. -/
noncomputable def phi (x : ℝ) : Multiplicative ℕ →* ℂ := powersHom ℂ (x : ℂ)

lemma phi_apply (x : ℝ) (k : ℕ) : phi x (Multiplicative.ofAdd k) = (x : ℂ) ^ k := by
  simp [phi]

/-- The evaluation points: real `x ≥ 1`. -/
def Phi : Set (Multiplicative ℕ →* ℂ) := {φ | ∃ x : ℝ, 1 ≤ x ∧ φ = phi x}

/-- Coefficients `1 / k ^ 2` (the value at `0` is `0`). -/
noncomputable def coef (k : ℕ) : ℂ := ((1 / (k : ℝ) ^ 2 : ℝ) : ℂ)

noncomputable def F (m : Multiplicative ℕ) : ℂ := coef (Multiplicative.toAdd m)

lemma psum_eq (f : Multiplicative ℕ → ℂ) (φ : Multiplicative ℕ →* ℂ) (n : ℕ) :
    psum f φ (Multiplicative.ofAdd n) =
      ∑ k ∈ Finset.range (n + 1), f (Multiplicative.ofAdd k) * φ (Multiplicative.ofAdd k) := by
  unfold psum
  have hI : Set.Iic (Multiplicative.ofAdd n) =
      Multiplicative.ofAdd '' (↑(Finset.range (n + 1)) : Set ℕ) := by
    ext m
    constructor
    · intro hm
      refine ⟨Multiplicative.toAdd m, ?_, by simp⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      have : Multiplicative.toAdd m ≤ n := hm
      omega
    · rintro ⟨k, hk, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      show k ≤ n
      omega
  rw [hI, finsum_mem_image Multiplicative.ofAdd.injective.injOn, finsum_mem_coe_finset]

/-- The order isomorphism `ℕ ≃o Multiplicative ℕ`. -/
def eo : ℕ ≃o Multiplicative ℕ :=
  { toEquiv := Multiplicative.ofAdd, map_rel_iff' := Multiplicative.ofAdd_le }

lemma seriesTo_iff (f : Multiplicative ℕ → ℂ) (φ : Multiplicative ℕ →* ℂ) (s : ℂ) :
    SeriesTo f φ s ↔ Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), f (Multiplicative.ofAdd k) * φ (Multiplicative.ofAdd k))
        atTop (𝓝 s) := by
  unfold SeriesTo
  rw [← eo.map_atTop, tendsto_map'_iff]
  apply Iff.of_eq
  congr 1
  funext n
  exact psum_eq f φ n

/-- A power series vanishing at all real points of an interval `(u, v)`, `0 < u`, is zero. -/
lemma coeff_zero_of_vanish (a : ℕ → ℂ) (u v : ℝ) (hu : 0 < u) (huv : u < v)
    (h : ∀ t : ℝ, u < t → t < v →
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k * (t : ℂ) ^ k) atTop (𝓝 0)) :
    a = 0 := by
  set r : ℝ := (u + v) / 2 with hr
  have hur : u < r := by rw [hr]; linarith
  have hrv : r < v := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hS := h r hur hrv
  have hterm : Tendsto (fun n : ℕ => a (n + 1) * (r : ℂ) ^ (n + 1)) atTop (𝓝 0) := by
    have h2 := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
    simp only [sub_self] at h2
    refine h2.congr (fun n => ?_)
    simp only [Function.comp]
    rw [Finset.sum_range_succ (n := n + 1)]
    ring
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a with hp
  have hpn : ∀ n, ‖p n‖ = ‖a n‖ := fun n => FormalMultilinearSeries.ofScalars_norm ℂ a n
  set rn : NNReal := ⟨r, hr0.le⟩ with hrn
  have hrad : (rn : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    show Tendsto (fun n : ℕ => ‖p n‖ * r ^ n) atTop (𝓝 0)
    have : Tendsto (fun n : ℕ => ‖a n‖ * r ^ n) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have := hterm.norm
      simp only [norm_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0] at this
      exact this
    simpa [hpn] using this
  have hradpos : 0 < p.radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [ENNReal.coe_pos, hrn]
    exact_mod_cast hr0
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.eball (0 : ℂ) p.radius := by
    intro z hz
    rw [Metric.mem_eball, edist_dist]
    rw [Metric.mem_ball] at hz
    refine lt_of_lt_of_le ?_ hrad
    rw [ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.coe_ne_top]
    have hrr : ((rn : ENNReal)).toReal = r := by rw [ENNReal.coe_toReal, hrn]; rfl
    rw [hrr]; simpa using hz
  have hps := p.hasFPowerSeriesOnBall hradpos
  have hanal : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) r) :=
    hps.analyticOnNhd.mono hball
  have hreal : ∀ t : ℝ, u < t → t < r → p.sum (t : ℂ) = 0 := by
    intro t ht1 ht2
    have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      exact ht2
    have hsum := p.hasSum hmem
    have hsum' : HasSum (fun n => a n * (t : ℂ) ^ n) (p.sum t) := by
      refine hsum.congr_fun ?_
      intro n
      simp [hp, mul_comm]
    have h1 := hsum'.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 (h t ht1 (by linarith))
  set z0 : ℝ := (u + r) / 2 with hz0
  have hfreq : ∃ᶠ z in 𝓝[≠] (z0 : ℂ), p.sum z = 0 := by
    set w : ℕ → ℝ := fun n => z0 + (r - u) / 4 * (1 / ((n : ℝ) + 1)) with hw
    have hwpos : ∀ n : ℕ, 0 < (r - u) / 4 * (1 / ((n : ℝ) + 1)) := by
      intro n
      apply mul_pos
      · linarith
      · positivity
    have hwle : ∀ n : ℕ, (r - u) / 4 * (1 / ((n : ℝ) + 1)) ≤ (r - u) / 4 := by
      intro n
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have : 0 ≤ (r - u) / 4 := by linarith
      nlinarith
    have hlim : Tendsto (fun n => ((w n : ℝ) : ℂ)) atTop (𝓝[≠] (z0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto w atTop (𝓝 z0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((r - u) / 4)).const_add z0
          rw [mul_zero, add_zero] at this
          exact this
        exact (Complex.continuous_ofReal.tendsto _).comp this
      · refine Eventually.of_forall (fun n => ?_)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have := Complex.ofReal_injective heq
        have := hwpos n
        rw [hw] at *
        simp only at *
        linarith
    refine hlim.frequently (Frequently.of_forall (fun n => ?_))
    apply hreal
    · have := hwpos n
      simp only [hw, hz0]
      linarith
    · have := hwle n
      simp only [hw, hz0]
      linarith
  have hz0mem : (z0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by rw [hz0]; linarith)]
    rw [hz0]; linarith
  have hzero := hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hz0mem hfreq
  have hev : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr0) hzero
  have hp0 : p = 0 := (hps.hasFPowerSeriesAt.congr hev).eq_zero
  funext n
  have := hpn n
  rw [hp0] at this
  simp only [FormalMultilinearSeries.zero_apply, norm_zero] at this
  exact norm_eq_zero.mp this.symm

/-- At `x > 1` the series of `F` diverges. -/
lemma not_conv (x : ℝ) (hx : 1 < x) : ¬ ∃ s, SeriesTo F (phi x) s := by
  rintro ⟨s, hs⟩
  rw [seriesTo_iff] at hs
  have h2 := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  simp only [sub_self] at h2
  have hterm : Tendsto (fun n : ℕ => coef (n + 1) * (x : ℂ) ^ (n + 1)) atTop (𝓝 0) := by
    refine h2.congr (fun n => ?_)
    simp only [Function.comp]
    rw [Finset.sum_range_succ (n := n + 1)]
    simp [F, phi_apply, pow_succ]
  have hx0 : 0 < x := by linarith
  have e1 := (hterm.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
  have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 2 hx).comp (tendsto_add_atTop_nat 1)
  have e2 := hpow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  simp only [Function.comp] at hn2
  have hnorm : ‖coef (n + 1) * (x : ℂ) ^ (n + 1)‖ = x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, coef, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx0, abs_of_pos (by positivity)]
    ring
  rw [hnorm] at hn1
  have hA : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hB : 0 < x ^ (n + 1) := by positivity
  rw [div_lt_one hA] at hn1
  rw [div_lt_one hB] at hn2
  linarith

/-- At `x = 1` the series of `F` converges. -/
lemma conv_one : ∃ s, SeriesTo F (phi 1) s := by
  have hsum : Summable (fun k : ℕ => (1 / (k : ℝ) ^ 2 : ℝ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsumC : Summable (fun k : ℕ => coef k) := by
    unfold coef
    exact Complex.summable_ofReal.mpr hsum
  refine ⟨∑' k, coef k, ?_⟩
  rw [seriesTo_iff]
  have := hsumC.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine this.congr (fun n => ?_)
  simp [F, phi_apply]

lemma mem_conv_iff (ψ : Phi) : ψ ∈ convSet Phi F ↔ ∃ s, SeriesTo F (ψ : Multiplicative ℕ →* ℂ) s :=
  Iff.rfl

/-- The point `φ_x` of `Phi`, for `x` clamped to `[1, ∞)`. -/
noncomputable def pt (t : ℝ) : Phi := ⟨phi (max 1 t), max 1 t, le_max_left _ _, rfl⟩

lemma pt_continuous : @Continuous ℝ Phi _ (ptTop Phi) pt := by
  let _ : TopologicalSpace Phi := ptTop Phi
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  show Continuous (fun t : ℝ => phi (max 1 t) m)
  simp only [phi, powersHom_apply]
  exact (Complex.continuous_ofReal.comp (continuous_const.max continuous_id)).pow _

lemma gfs : IsGFS Phi := by
  refine ⟨@wellFounded_lt ℕ _ _, fun a b => Set.finite_Icc (α := ℕ) a b,
    ⟨phi 1, 1, le_rfl, rfl⟩, ?_⟩
  intro f U hU hne hU0
  let _ : TopologicalSpace Phi := ptTop Phi
  obtain ⟨ψ, hψ⟩ := hne
  obtain ⟨x0, hx0, hψx⟩ := ψ.2
  have hpre : IsOpen (pt ⁻¹' U) := hU.preimage pt_continuous
  have hx0mem : x0 ∈ pt ⁻¹' U := by
    show pt x0 ∈ U
    have : pt x0 = ψ := by
      apply Subtype.ext
      show phi (max 1 x0) = ψ.1
      rw [max_eq_right hx0, hψx]
    rw [this]; exact hψ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre x0 hx0mem
  have key : (fun k : ℕ => f (Multiplicative.ofAdd k)) = 0 := by
    apply coeff_zero_of_vanish _ x0 (x0 + ε) (by linarith) (by linarith)
    intro t ht1 ht2
    have htU : pt t ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have := hU0 (pt t) htU
    rw [seriesTo_iff] at this
    refine this.congr (fun n => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [pt]
    rw [max_eq_right (by linarith), phi_apply]
  funext m
  have := congrFun key (Multiplicative.toAdd m)
  simpa using this

lemma interior_empty : @interior _ (ptTop Phi) (convSet Phi F) = ∅ := by
  let _ : TopologicalSpace Phi := ptTop Phi
  apply Set.eq_empty_of_forall_notMem
  intro ψ hψ
  have hmem : ψ ∈ convSet Phi F := interior_subset hψ
  obtain ⟨x, hx1, hψx⟩ := ψ.2
  have hx : x = 1 := by
    rcases eq_or_lt_of_le hx1 with h | h
    · exact h.symm
    · exfalso
      apply not_conv x h
      rw [← hψx]
      exact hmem
  -- the curve `t ↦ φ_{1 + |t|}`
  have hpre : IsOpen (pt ⁻¹' interior (convSet Phi F)) := isOpen_interior.preimage pt_continuous
  have h1mem : (1 : ℝ) ∈ pt ⁻¹' interior (convSet Phi F) := by
    show pt 1 ∈ interior (convSet Phi F)
    have : pt 1 = ψ := by
      apply Subtype.ext
      show phi (max 1 1) = ψ.1
      rw [max_self, hψx, hx]
    rw [this]; exact hψ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 1 h1mem
  have hin : pt (1 + ε / 2) ∈ convSet Phi F := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  apply not_conv (1 + ε / 2) (by linarith)
  have := (mem_conv_iff _).mp hin
  simp only [pt] at this
  rwa [max_eq_right (by linarith)] at this

end OMA.Sol_mo_466095

open OMA.Sol_mo_466095 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := by
  intro h
  have h1mem : (⟨phi 1, 1, le_rfl, rfl⟩ : Phi) ∈ OMA.S_mo_466095.convSet Phi F := conv_one
  rcases h (Multiplicative ℕ) Phi gfs F interior_empty with h1 | ⟨φ₀, h0, h1⟩
  · rw [h1] at h1mem
    exact h1mem
  · rw [h1, Set.mem_singleton_iff] at h1mem
    have hne : Multiplicative.ofAdd (1 : ℕ) ≠ 1 := by
      intro h'
      have := congrArg Multiplicative.toAdd h'
      simp at this
    have := h0 (Multiplicative.ofAdd 1) hne
    rw [← h1mem] at this
    simp [phi] at this
