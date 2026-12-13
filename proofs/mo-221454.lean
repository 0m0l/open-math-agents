import OMAStatements.S_mo_221454
import Mathlib

namespace OMA.Aux221454

open Filter Topology

theorem odd_sq (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0)
    (hodd : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0) :
    ∃ K : ℝ → ℝ, AnalyticAt ℝ K 0 ∧ K 0 = deriv f 0 ∧ ∀ᶠ t in 𝓝 0, f t = t * K (t ^ 2) := by
  obtain ⟨p, R, hp⟩ := hf
  have hcoef : ∀ n, (n.factorial : ℝ) * p.coeff n = iteratedDeriv n f 0 := by
    intro n
    have h1 := hp.factorial_smul (1 : ℝ) n
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, nsmul_eq_mul]
    rfl
  have heven : ∀ k, p.coeff (2 * k) = 0 := by
    intro k
    have h := hcoef (2 * k)
    rw [hodd k] at h
    have hne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hne
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρrad : (ρ : ENNReal) < p.radius := lt_of_lt_of_le hρR hp.r_le
  have hs := p.summable_norm_mul_pow hρrad
  set c : ℕ → ℝ := fun j => p.coeff (2 * j + 1) with hc
  set q := FormalMultilinearSeries.ofScalars ℝ c with hq
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hs2 : Summable (fun j => ‖q j‖ * ((ρ ^ 2 : NNReal) : ℝ) ^ j) := by
    have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
      intro a b h; simp at h; omega
    have h3 := hs.comp_injective hinj
    have h4 := h3.mul_left ((ρ : ℝ)⁻¹)
    refine h4.congr ?_
    intro j
    simp only [Function.comp, hq, FormalMultilinearSeries.ofScalars_norm, hc]
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    push_cast
    field_simp
    ring
  have hrad : ((ρ ^ 2 : NNReal) : ENNReal) ≤ q.radius := q.le_radius_of_summable_norm hs2
  have hqpos : 0 < q.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (pow_pos (ENNReal.coe_pos.mp hρ0) 2)) hrad
  have hK := q.hasFPowerSeriesOnBall hqpos
  refine ⟨q.sum, hK.analyticAt, ?_, ?_⟩
  · have h0 := hK.coeff_zero (fun _ => (0:ℝ))
    rw [← h0]
    have := hcoef 1
    simp at this
    simp [hq, hc, FormalMultilinearSeries.ofScalars, this]
  · have hball : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hρpos
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have htR : t ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      calc (‖t‖₊ : ENNReal) < ρ := by exact_mod_cast ht
        _ < R := hρR
    have hf1 := hp.hasSum htR
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hf1
    have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
      intro a b h; simp at h; omega
    have hf2 : HasSum (fun j : ℕ => t ^ (2 * j + 1) * p.coeff (2 * j + 1)) (f t) := by
      have := (hinj.hasSum_iff (f := fun n => t ^ n * p.coeff n) ?_).mpr hf1
      · exact this
      · intro n hn
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
        · simp [heven k]
        · exact absurd ⟨k, rfl⟩ hn
    have ht2 : t ^ 2 ∈ Metric.eball (0 : ℝ) q.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hrad
      have : ‖t ^ 2‖₊ < ρ ^ 2 := by
        rw [nnnorm_pow]
        have : ‖t‖₊ < ρ := by exact_mod_cast ht
        exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
      exact_mod_cast this
    have hK2 := hK.hasSum ht2
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, hq,
      FormalMultilinearSeries.coeff_ofScalars] at hK2
    have hK3 := hK2.mul_left t
    refine hf2.unique (hK3.congr_fun ?_)
    intro j
    simp only [hc]
    ring

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454

theorem lower_bound {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (γ : ℝ → E n) (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = 0)
    (hmap : MapsTo γ (Icc 0 1) (Metric.ball 0 r)) :
    ‖γ 1‖ ≤ pathLength G γ := by
  unfold pathLength
  set I : ℝ → ℝ := fun s => Real.sqrt (G (γ s) (deriv γ s) (deriv γ s)) with hI
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hIc : ContinuousOn I (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => G (γ s)) (Icc 0 1) := hGc.comp hγc.continuousOn hmap
    have h2 := (h1.clm_apply hdc.continuousOn).clm_apply hdc.continuousOn
    exact h2.sqrt
  have hInn : ∀ s, 0 ≤ I s := fun s => Real.sqrt_nonneg _
  have hderiv : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    ((hγ.differentiable one_ne_zero) s).hasDerivAt
  -- the last zero of γ
  set Z := {s ∈ Icc (0:ℝ) 1 | γ s = 0} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_eq hγc continuous_const)
  have hZne : Z.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, h0⟩⟩
  have hZb : BddAbove Z := ⟨1, fun s hs => hs.1.2⟩
  set s0 := sSup Z with hs0
  have hs0Z : s0 ∈ Z := hZc.csSup_mem hZne hZb
  have hs0le : s0 ≤ 1 := hs0Z.1.2
  have hs0ge : 0 ≤ s0 := hs0Z.1.1
  have hafter : ∀ s, s0 < s → s ≤ 1 → γ s ≠ 0 := by
    intro s hs hs1 hγs
    have : s ≤ s0 := le_csSup hZb ⟨⟨le_trans hs0ge hs.le, hs1⟩, hγs⟩
    linarith
  have hint : IntervalIntegrable I MeasureTheory.volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have hint1 : IntervalIntegrable I MeasureTheory.volume 0 s0 :=
    hint.mono_set (by rw [uIcc_of_le hs0ge, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs0le)
  have hint2 : IntervalIntegrable I MeasureTheory.volume s0 1 :=
    hint.mono_set (by rw [uIcc_of_le hs0le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs0ge le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnn1 : 0 ≤ ∫ s in (0:ℝ)..s0, I s := intervalIntegral.integral_nonneg hs0ge (fun s _ => hInn s)
  have hmain : ‖γ 1‖ - ‖γ s0‖ ≤ ∫ s in s0..1, I s := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs0le
      (hγc.norm.continuousOn)
      (g' := fun s => inner ℝ (γ s) (deriv γ s) / ‖γ s‖)
    · intro s hs
      have hne := hafter s hs.1 hs.2.le
      have hpos : 0 < inner ℝ (γ s) (γ s) := real_inner_self_pos.mpr hne
      have h1 := (hderiv s).inner ℝ (hderiv s)
      have h2 := h1.sqrt hpos.ne'
      have h3 : (fun t => Real.sqrt (inner ℝ (γ t) (γ t))) = fun t => ‖γ t‖ := by
        funext t; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [h3] at h2
      have h4 : (inner ℝ (γ s) (deriv γ s) + inner ℝ (deriv γ s) (γ s)) /
          (2 * Real.sqrt (inner ℝ (γ s) (γ s))) = inner ℝ (γ s) (deriv γ s) / ‖γ s‖ := by
        rw [real_inner_comm (deriv γ s) (γ s), real_inner_self_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]
        have : ‖γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        field_simp
        ring
      rw [h4] at h2
      exact h2.hasDerivWithinAt
    · exact (hIc.mono (Icc_subset_Icc hs0ge le_rfl)).integrableOn_Icc
    · intro s hs
      have hne := hafter s hs.1 hs.2.le
      have hsI : s ∈ Icc (0:ℝ) 1 := ⟨le_trans hs0ge hs.1.le, hs.2.le⟩
      have hl := hGlow (γ s) (hmap hsI) (deriv γ s) hne
      calc inner ℝ (γ s) (deriv γ s) / ‖γ s‖
          ≤ |inner ℝ (γ s) (deriv γ s) / ‖γ s‖| := le_abs_self _
        _ = Real.sqrt ((inner ℝ (γ s) (deriv γ s) / ‖γ s‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ I s := Real.sqrt_le_sqrt hl
  have hγs0 : γ s0 = 0 := hs0Z.2
  rw [hγs0, norm_zero, sub_zero] at hmain
  linarith

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454

theorem cs_div {n : ℕ} (y w : E n) (hy : y ≠ 0) : (inner ℝ y w / ‖y‖) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h := abs_real_inner_le_norm y w
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : (inner ℝ y w) ^ 2 ≤ (‖y‖ * ‖w‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [this]

theorem radial {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (hGrad : ∀ x ∈ Metric.ball (0 : E n) r, ∀ s ∈ Icc (0:ℝ) 1, G (s • x) x x = ‖x‖ ^ 2) :
    ∀ x ∈ Metric.ball (0 : E n) r, IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧
      γ 1 = x ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧ d = pathLength G γ} ‖x‖ := by
  intro x hx
  constructor
  · refine ⟨fun s => s • x, ?_, by simp, by simp, ?_, ?_⟩
    · exact contDiff_id.smul contDiff_const
    · intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact hs.2
        _ < r := by simpa using hx
    · unfold pathLength
      have hd : ∀ s, deriv (fun s : ℝ => s • x) s = x := fun s => by
        simpa using ((hasDerivAt_id s).smul_const x).deriv
      simp only [hd]
      rw [intervalIntegral.integral_congr (g := fun _ => ‖x‖)]
      · simp
      · intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        simp only
        rw [hGrad x hx s hs, Real.sqrt_sq (norm_nonneg _)]
  · rintro d ⟨γ, hγ, h0, h1, hmap, rfl⟩
    rw [← h1]
    exact lower_bound G r hGc hGlow γ hγ h0 hmap

theorem inner_one (a b : E 0) : inner ℝ a b = a 0 * b 0 := by
  simp [PiLp.inner_apply]
  ring

theorem tip_zero (f : ℝ → ℝ) (g : E 0 → Form 0) : hasSmoothTip f g := by
  refine ⟨id, id, 1, fun _ => innerSL ℝ, ⟨contDiff_id, contDiff_id, fun x hx => hx,
    fun x hx => hx, fun x _ => rfl, fun x _ => rfl⟩, one_pos, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm],
      fun u hu => by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hu⟩
  · intro x _ hx u v
    unfold polarForm angularPullback
    set θ := ‖x‖⁻¹ • x with hθ
    have hθn : ‖θ‖ = 1 := by
      rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hθ0 : θ 0 * θ 0 = 1 := by
      have := real_inner_self_eq_norm_sq θ
      rw [hθn, inner_one] at this; simpa using this
    have htp : ∀ w, tangentPart θ w = 0 := by
      intro w; ext i; fin_cases i
      simp [tangentPart, inner_one]
      linear_combination (-(w.ofLp 0)) * hθ0
    simp only [htp, map_zero, zero_apply, mul_zero, add_zero]
    rw [show ((innerSL ℝ) u) v = inner ℝ u v from rfl]
    rw [inner_one, inner_one, inner_one]
    linear_combination (-(u.ofLp 0 * v.ofLp 0)) * hθ0
  · apply radial
    · exact continuousOn_const
    · intro y _ w hy
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; exact cs_div y w hy
    · intro x _ s _
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454

theorem mem_sphere_iff {n : ℕ} (θ : E n) : θ ∈ sphere n ↔ ‖θ‖ = 1 := by
  simp [sphere]

theorem tp_orth {n : ℕ} (θ u : E n) (h : inner ℝ θ u = 0) : tangentPart θ u = u := by
  simp [tangentPart, h]

theorem tp_self {n : ℕ} (θ : E n) (h : ‖θ‖ = 1) : tangentPart θ θ = 0 := by
  simp [tangentPart, real_inner_self_eq_norm_sq, h]

theorem pb_zero {n : ℕ} (g : E n → Form n) (φ : E n → E n) (θ : E n) :
    angularPullback g φ θ 0 0 = 0 := by
  simp [angularPullback]

theorem polar_pos {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n) (θ : E n)
    (hθ : ‖θ‖ = 1) (t : ℝ) (ht : 0 < t) (u v : E n) :
    polarForm f g φ (t • θ) u v = inner ℝ θ u * inner ℝ θ v +
      (f t / t) ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v) := by
  have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, Real.norm_eq_abs, abs_of_pos ht, mul_one]
  have hθ' : ‖t • θ‖⁻¹ • (t • θ) = θ := by
    rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  simp only [polarForm]
  rw [hθ', hn]

theorem polar_neg {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n) (θ : E n)
    (hθ : ‖θ‖ = 1) (t : ℝ) (ht : t < 0) (u v : E n) :
    polarForm f g φ (t • θ) u v = inner ℝ θ u * inner ℝ θ v +
      (f (-t) / t) ^ 2 * angularPullback g φ (-θ) (tangentPart (-θ) u) (tangentPart (-θ) v) := by
  have hn : ‖t • θ‖ = -t := by rw [norm_smul, hθ, Real.norm_eq_abs, abs_of_neg ht, mul_one]
  have hθ' : ‖t • θ‖⁻¹ • (t • θ) = -θ := by
    rw [hn, smul_smul]
    have : (-t)⁻¹ * t = -1 := by rw [← neg_inv, neg_mul, inv_mul_cancel₀ ht.ne]
    rw [this, neg_one_smul]
  simp only [polarForm]
  rw [hθ', hn, inner_neg_left, inner_neg_left]
  have : (f (-t) / -t) ^ 2 = (f (-t) / t) ^ 2 := by rw [div_neg, neg_sq]
  rw [this]; ring

theorem forward (n : ℕ) (hn : 0 < n) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n)
    (ha : 0 < a) (hf : ContDiff ℝ ⊤ f) (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Ioo 0 a, 0 < f t)
    (hgsym : ∀ θ ∈ sphere n, ∀ u v, g θ u v = g θ v u)
    (hT : hasSmoothTip f g) :
    ∃ (φ ψ : E n → E n) (c : ℝ), angularChange φ ψ ∧ 0 < c ∧ c * deriv f 0 = 1 ∧
      (∀ k : ℕ, iteratedDeriv (2*k) f 0 = 0) ∧
      ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
        angularPullback g φ θ u v = c^2 * inner ℝ u v := by
  obtain ⟨φ, ψ, r, G, hφψ, hr, hGs, hGsp, hGpol, -⟩ := hT
  have hball : Metric.ball (0 : E n) r ∈ 𝓝 (0 : E n) := Metric.ball_mem_nhds 0 hr
  have hGc0 : ContinuousAt G 0 := hGs.continuousOn.continuousAt hball
  have hmemball : ∀ t : ℝ, |t| < r → ∀ θ : E n, ‖θ‖ = 1 → t • θ ∈ Metric.ball (0 : E n) r := by
    intro t ht θ hθ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs]; exact ht
  -- limit of G along a ray
  have hlim : ∀ θ : E n, ∀ u v : E n,
      Tendsto (fun t : ℝ => G (t • θ) u v) (𝓝[>] 0) (𝓝 (G 0 u v)) := by
    intro θ u v
    have h1 : Tendsto (fun t : ℝ => t • θ) (𝓝 0) (𝓝 (0 : E n)) := by
      have h := (tendsto_id (x := 𝓝 (0:ℝ))).smul_const θ
      rw [zero_smul] at h
      exact h
    have h2 := (hGc0.tendsto.comp h1)
    have h3 : Continuous (fun B : Form n => B u v) := by fun_prop
    exact ((h3.tendsto _).comp h2).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  -- G 0 is the Euclidean form on the diagonal
  have hG0 : ∀ w : E n, G 0 w w = ‖w‖ ^ 2 := by
    have hunit : ∀ θ : E n, ‖θ‖ = 1 → G 0 θ θ = 1 := by
      intro θ hθ
      refine tendsto_nhds_unique (hlim θ θ θ) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hpos_ev] with t ht
      rw [hGpol _ (hmemball t (by rw [abs_of_pos ht.1]; exact ht.2) θ hθ)
        (smul_ne_zero ht.1.ne' (by rw [← norm_ne_zero_iff, hθ]; norm_num)),
        polar_pos f g φ θ hθ t ht.1, tp_self θ hθ, pb_zero, real_inner_self_eq_norm_sq, hθ]
      ring
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hθ : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
      have h1 := hunit _ hθ
      set θ := ‖w‖⁻¹ • w with hθdef
      have hw' : ‖w‖ • θ = w := by rw [hθdef, smul_smul, mul_inv_cancel₀ hwn, one_smul]
      calc G 0 w w = G 0 (‖w‖ • θ) (‖w‖ • θ) := by rw [hw']
        _ = ‖w‖ * (‖w‖ * G 0 θ θ) := by
          rw [(G 0).map_smul, ContinuousLinearMap.smul_apply, (G 0 θ).map_smul, smul_eq_mul,
            smul_eq_mul]
        _ = ‖w‖ ^ 2 := by rw [h1]; ring
  -- slope limit
  have hfd : HasDerivAt f (deriv f 0) 0 :=
    ((hf.differentiable (by simp)) 0).hasDerivAt
  have hslope : Tendsto (fun t => f t / t) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
    have := hasDerivAt_iff_tendsto_slope.mp hfd
    refine this.congr ?_
    intro t; simp [slope_def_field, hf0]
  have hslope_pos : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
    hslope.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
  -- key identity on the sphere
  have hkey : ∀ θ : E n, ‖θ‖ = 1 → ∀ u : E n, inner ℝ θ u = 0 →
      deriv f 0 ^ 2 * angularPullback g φ θ u u = ‖u‖ ^ 2 := by
    intro θ hθ u hu
    rw [← hG0 u]
    refine tendsto_nhds_unique ?_ (hlim θ u u)
    have h1 : Tendsto (fun t => (f t / t) ^ 2 * angularPullback g φ θ u u) (𝓝[>] 0)
        (𝓝 (deriv f 0 ^ 2 * angularPullback g φ θ u u)) :=
      (hslope_pos.pow 2).mul tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [hpos_ev] with t ht
    rw [hGpol _ (hmemball t (by rw [abs_of_pos ht.1]; exact ht.2) θ hθ)
      (smul_ne_zero ht.1.ne' (by rw [← norm_ne_zero_iff, hθ]; norm_num)),
      polar_pos f g φ θ hθ t ht.1, tp_orth θ u hu, hu]
    ring
  -- a unit vector and an orthogonal unit vector
  set θ0 : E n := EuclideanSpace.single 0 1 with hθ0
  set u0 : E n := EuclideanSpace.single ⟨1, by omega⟩ 1 with hu0
  have hθ0n : ‖θ0‖ = 1 := by simp [hθ0]
  have hu0n : ‖u0‖ = 1 := by simp [hu0]
  have horth : inner ℝ θ0 u0 = 0 := by
    simp [hθ0, hu0, EuclideanSpace.inner_single_left]
  have horth' : inner ℝ (-θ0) u0 = 0 := by rw [inner_neg_left, horth, neg_zero]
  have hnθ0 : ‖-θ0‖ = 1 := by rw [norm_neg, hθ0n]
  have hk0 := hkey θ0 hθ0n u0 horth
  rw [hu0n, one_pow] at hk0
  have hd0 : deriv f 0 ≠ 0 := by
    intro h; rw [h] at hk0; simp at hk0
  have hdnn : 0 ≤ deriv f 0 := by
    refine ge_of_tendsto hslope_pos ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact (div_pos (hfpos t ht) ht.1).le
  have hdpos : 0 < deriv f 0 := lt_of_le_of_ne hdnn (Ne.symm hd0)
  refine ⟨φ, ψ, (deriv f 0)⁻¹, hφψ, inv_pos.mpr hdpos, inv_mul_cancel₀ hd0, ?_, ?_⟩
  · -- even derivatives vanish
    have hGan : AnalyticOnNhd ℝ G (Metric.ball 0 r) :=
      (Metric.isOpen_ball.analyticOn_iff_analyticOnNhd).mp hGs.analyticOn
    have hfan : AnalyticOnNhd ℝ f univ := hf.analyticOnNhd
    set L : Form n →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ u0).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) u0) with hL
    set q : ℝ → ℝ := fun t => G (t • θ0) u0 u0 with hq
    have hqan : AnalyticOnNhd ℝ q (Ioo (-r) r) := by
      intro t ht
      have h1 : AnalyticAt ℝ (fun t : ℝ => t • θ0) t := analyticAt_id.smul analyticAt_const
      have h2 : AnalyticAt ℝ G (t • θ0) :=
        hGan _ (hmemball t (abs_lt.mpr ⟨ht.1, ht.2⟩) θ0 hθ0n)
      have h3 := (L.analyticAt _).comp_of_eq (h2.comp_of_eq h1 rfl) rfl
      refine h3.congr (Filter.Eventually.of_forall fun s => ?_)
      simp [hL, hq]
    set H : ℝ → ℝ := fun t => deriv f 0 ^ 2 * t ^ 2 * q t - f t ^ 2 with hH
    have hHan : AnalyticOnNhd ℝ H (Ioo (-r) r) := by
      intro t ht
      exact (((analyticAt_const.mul (analyticAt_id.pow 2)).mul (hqan t ht))).sub
        ((hfan t (mem_univ _)).pow 2)
    set r' := min r a with hr'
    have hr'pos : 0 < r' := lt_min hr ha
    have hHpos : ∀ t ∈ Ioo 0 r', H t = 0 := by
      intro t ht
      have ht1 : 0 < t := ht.1
      have htr : t < r := lt_of_lt_of_le ht.2 (min_le_left _ _)
      simp only [hH, hq]
      rw [hGpol _ (hmemball t (by rw [abs_of_pos ht1]; exact htr) θ0 hθ0n)
        (smul_ne_zero ht1.ne' (by rw [← norm_ne_zero_iff, hθ0n]; norm_num)),
        polar_pos f g φ θ0 hθ0n t ht1, tp_orth θ0 u0 horth, horth]
      field_simp
      linear_combination (f t ^ 2) * hk0
    have hHzero : EqOn H 0 (Ioo (-r) r) := by
      apply hHan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
        (z₀ := r' / 2)
      · constructor
        · linarith
        · linarith [min_le_left r a]
      · filter_upwards [Ioo_mem_nhds (by linarith : (0:ℝ) < r' / 2) (by linarith : r' / 2 < r')]
          with t ht
        exact hHpos t ht
    have hk1 := hkey (-θ0) hnθ0 u0 horth'
    rw [hu0n, one_pow] at hk1
    have hsq : ∀ t ∈ Ioo (-r) 0, f t ^ 2 = f (-t) ^ 2 := by
      intro t ht
      have h0 := hHzero ⟨ht.1, lt_trans ht.2 hr⟩
      simp only [hH, hq, Pi.zero_apply] at h0
      rw [hGpol _ (hmemball t (by rw [abs_of_neg ht.2]; linarith [ht.1]) θ0 hθ0n)
        (smul_ne_zero ht.2.ne (by rw [← norm_ne_zero_iff, hθ0n]; norm_num)),
        polar_neg f g φ θ0 hθ0n t ht.2, tp_orth (-θ0) u0 horth', horth] at h0
      have htne : t ≠ 0 := ht.2.ne
      field_simp at h0
      linear_combination -h0 + (f (-t) ^ 2) * hk1
    -- sign of f on the left
    have hneg_ev : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 < f t / t :=
      (hslope.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_lt ht))).eventually
        (lt_mem_nhds hdpos)
    obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_ev)
    have hodd : ∀ t, |t| < min δ r' → f (-t) = -f t := by
      have hleft : ∀ s, -min δ r' < s → s < 0 → f s = -f (-s) := by
        intro s hs1 hs2
        have hsδ : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hs2]; linarith [min_le_left δ r']
        have h1 : 0 < f s / s := hδprop hsδ hs2
        have hfs : f s < 0 := by
          by_contra hc; rw [not_lt] at hc
          have : f s / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc hs2.le
          linarith
        have hfms : 0 < f (-s) := hfpos (-s) ⟨by linarith, by
          have := min_le_right δ r'; have := min_le_right r a; linarith⟩
        have h2 := hsq s ⟨by have := min_le_right δ r'; have := min_le_left r a; linarith, hs2⟩
        have h3 : (f s + f (-s)) * (f s - f (-s)) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with h | h
        · linarith
        · linarith
      intro t ht
      rcases lt_trichotomy t 0 with h | h | h
      · have := hleft t (by linarith [neg_abs_le t, abs_of_neg h]) h
        linarith
      · subst h; simp [hf0]
      · have := hleft (-t) (by rw [abs_of_pos h] at ht; linarith) (by linarith)
        simpa using this
    intro k
    have hev : (fun t => f (-t)) =ᶠ[𝓝 0] (fun t => -f t) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hδ hr'pos)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hodd t ht
    have e1 := hev.iteratedDeriv_eq (2 * k)
    rw [iteratedDeriv_comp_neg] at e1
    have e2 : iteratedDeriv (2 * k) (fun t => -f t) 0 = -iteratedDeriv (2 * k) f 0 :=
      iteratedDeriv_neg (2 * k) f 0
    rw [e2] at e1
    simp [pow_mul] at e1
    linarith
  · intro θ hθ u v hu hv
    rw [mem_sphere_iff] at hθ
    have hsymm : angularPullback g φ θ v u = angularPullback g φ θ u v := by
      unfold angularPullback
      exact hgsym _ (hφψ.2.2.1 ((mem_sphere_iff θ).mpr hθ)) _ _
    have huv := hkey θ hθ (u + v) (by rw [inner_add_right, hu, hv, add_zero])
    have huu := hkey θ hθ u hu
    have hvv := hkey θ hθ v hv
    have hexp : angularPullback g φ θ (u + v) (u + v) = angularPullback g φ θ u u +
        angularPullback g φ θ u v + angularPullback g φ θ v u + angularPullback g φ θ v v := by
      simp only [angularPullback, map_add, ContinuousLinearMap.add_apply]; ring
    rw [hexp, hsymm] at huv
    have hn2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
    rw [hn2] at huv
    rw [inv_pow]
    field_simp
    linear_combination huv / 2 - huu / 2 - hvv / 2

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454

noncomputable def innerF (n : ℕ) : Form n := innerSL ℝ

theorem innerF_apply {n : ℕ} (u v : E n) : innerF n u v = inner ℝ u v := rfl

noncomputable def B {n : ℕ} (x : E n) : Form n :=
  (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem B_apply {n : ℕ} (x u v : E n) : B x u v = inner ℝ x u * inner ℝ x v := by
  simp only [B, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454

theorem backward (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n)
    (ha : 0 < a) (hf : ContDiff ℝ ⊤ f)
    (φ ψ : E n → E n) (c : ℝ) (hφψ : angularChange φ ψ) (hcd : c * deriv f 0 = 1)
    (hodd : ∀ k : ℕ, iteratedDeriv (2*k) f 0 = 0)
    (hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = c^2 * inner ℝ u v) :
    hasSmoothTip f g := by
  obtain ⟨K0, hK0an, hK00, hK0f⟩ := odd_sq f (hf.analyticOnNhd (s := univ) 0 (mem_univ 0)) hodd
  set K : ℝ → ℝ := fun s => c * K0 s with hK
  have hKan : AnalyticAt ℝ K 0 := analyticAt_const.mul hK0an
  have hK1 : K 0 = 1 := by simp only [hK, hK00, hcd]
  set h : ℝ → ℝ := fun s => 1 - K s ^ 2 with hh
  have hhan : AnalyticAt ℝ h 0 := analyticAt_const.sub (hKan.pow 2)
  set L : ℝ → ℝ := dslope h 0 with hLdef
  have hLan : AnalyticAt ℝ L 0 := by
    obtain ⟨p, hp⟩ := hhan
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hL : ∀ s, s ≠ 0 → L s * s = 1 - K s ^ 2 := by
    intro s hs
    simp only [hLdef, dslope_of_ne _ hs, slope_def_field, hh, hK1]
    field_simp
    ring
  have hev : ∀ᶠ s in 𝓝 (0:ℝ),
      AnalyticAt ℝ K s ∧ AnalyticAt ℝ L s ∧ 0 < K s ∧ f s = s * K0 (s ^ 2) :=
    hKan.eventually_analyticAt.and (hLan.eventually_analyticAt.and
      ((hKan.continuousAt.eventually (lt_mem_nhds (by rw [hK1]; norm_num))).and hK0f))
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.mp hev
  set r := min (min 1 ρ) a with hr
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) ha
  have hx1 : ∀ x ∈ Metric.ball (0 : E n) r, ‖x‖ < ρ ∧ ‖x‖ ^ 2 < ρ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h1 : ‖x‖ < 1 := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : ‖x‖ < ρ := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    refine ⟨h2, ?_⟩
    have : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    linarith
  have hP : ∀ x ∈ Metric.ball (0:E n) r, 0 < K (‖x‖ ^ 2) := by
    intro x hx
    have := hρP (y := ‖x‖ ^ 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact (hx1 x hx).2)
    exact this.2.2.1
  have hfK : ∀ x ∈ Metric.ball (0:E n) r, f ‖x‖ = ‖x‖ * K0 (‖x‖ ^ 2) := by
    intro x hx
    have := hρP (y := ‖x‖) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; exact (hx1 x hx).1)
    exact this.2.2.2
  set G : E n → Form n := fun x => K (‖x‖ ^ 2) ^ 2 • innerF n + L (‖x‖ ^ 2) • B x
    with hG
  have hGapp : ∀ x u v, G x u v =
      K (‖x‖ ^ 2) ^ 2 * inner ℝ u v + L (‖x‖ ^ 2) * (inner ℝ x u * inner ℝ x v) := by
    intro x u v
    simp only [hG, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      B_apply, innerF_apply]
  have hG0 : ∀ u v, G 0 u v = inner ℝ u v := by
    intro u v; rw [hGapp]; simp [hK1]
  -- algebraic identity for x ≠ 0
  have hGx : ∀ x : E n, x ≠ 0 → ∀ u v, G x u v = K (‖x‖ ^ 2) ^ 2 * inner ℝ u v +
      (1 - K (‖x‖ ^ 2) ^ 2) * (inner ℝ x u / ‖x‖) * (inner ℝ x v / ‖x‖) := by
    intro x hx u v
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxn
    rw [hGapp, ← hL _ hs]
    field_simp
  have hcont : ContDiffOn ℝ ⊤ G (Metric.ball 0 r) := by
    have hKon : ContDiffOn ℝ ⊤ K (Metric.ball 0 ρ) := by
      apply AnalyticOnNhd.contDiffOn _ Metric.isOpen_ball.uniqueDiffOn
      intro s hs
      exact (hρP (by simpa using hs)).1
    have hLon : ContDiffOn ℝ ⊤ L (Metric.ball 0 ρ) := by
      apply AnalyticOnNhd.contDiffOn _ Metric.isOpen_ball.uniqueDiffOn
      intro s hs
      exact (hρP (by simpa using hs)).2.1
    have hmaps : MapsTo (fun x : E n => ‖x‖ ^ 2) (Metric.ball 0 r) (Metric.ball 0 ρ) := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact (hx1 x hx).2
    have hns : ContDiffOn ℝ ⊤ (fun x : E n => ‖x‖ ^ 2) (Metric.ball 0 r) :=
      (contDiff_norm_sq ℝ).contDiffOn
    have h1 := (hKon.comp hns hmaps).pow 2
    have h2 := hLon.comp hns hmaps
    rw [contDiffOn_clm_apply]; intro u
    rw [contDiffOn_clm_apply]; intro v
    have hu : ContDiff ℝ ⊤ (fun x : E n => inner ℝ x u) := contDiff_id.inner ℝ contDiff_const
    have hv : ContDiff ℝ ⊤ (fun x : E n => inner ℝ x v) := contDiff_id.inner ℝ contDiff_const
    refine ((h1.mul (contDiffOn_const (c := inner ℝ u v))).add (h2.mul (hu.mul hv).contDiffOn)).congr ?_
    intro x _
    rw [hGapp]
    rfl
  refine ⟨φ, ψ, r, G, hφψ, hr0, hcont, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun u v => by rw [hGapp, hGapp, real_inner_comm u v]; ring, fun u hu => ?_⟩
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    by_cases hx0 : x = 0
    · rw [hx0, hG0, real_inner_self_eq_norm_sq]; positivity
    · rw [hGx x hx0, real_inner_self_eq_norm_sq]
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hKp := hP x hx
      set A := inner ℝ x u / ‖x‖ with hA
      have hcs : A ^ 2 ≤ ‖u‖ ^ 2 := cs_div x u hx0
      set k := K (‖x‖ ^ 2) with hk
      rcases le_or_gt (k ^ 2) 1 with hk1 | hk1
      · nlinarith [sq_nonneg A, pow_pos hKp 2, pow_pos hu' 2]
      · nlinarith [sq_nonneg A, pow_pos hKp 2, pow_pos hu' 2]
  · intro x hx hx0 u v
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    unfold polarForm
    simp only []
    set θ := ‖x‖⁻¹ • x with hθ
    have hθn : ‖θ‖ = 1 := by
      rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn]
    have hθs : θ ∈ sphere n := (mem_sphere_iff θ).mpr hθn
    have hθθ : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθn]; norm_num
    have htp : ∀ w, inner ℝ θ (tangentPart θ w) = 0 := by
      intro w; simp only [tangentPart, inner_sub_right, inner_smul_right, hθθ]; ring
    rw [hpb θ hθs _ _ (htp u) (htp v)]
    have htpi : inner ℝ (tangentPart θ u) (tangentPart θ v) =
        inner ℝ u v - inner ℝ θ u * inner ℝ θ v := by
      simp only [tangentPart, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hθθ, real_inner_comm θ u, RCLike.conj_to_real]
      ring
    have hθu : ∀ w, inner ℝ θ w = inner ℝ x w / ‖x‖ := by
      intro w; rw [hθ, inner_smul_left]; simp [div_eq_inv_mul]
    rw [htpi, hθu u, hθu v, hGx x hx0, hfK x hx]
    have hK2 : K (‖x‖ ^ 2) = c * K0 (‖x‖ ^ 2) := rfl
    rw [hK2]
    field_simp
    ring
  · apply radial
    · exact hcont.continuousOn
    · intro y hy w hy0
      rw [hGx y hy0]
      have hcs := cs_div y w hy0
      have hKp := hP y hy
      rw [real_inner_self_eq_norm_sq]
      set A := inner ℝ y w / ‖y‖
      nlinarith [pow_pos hKp 2]
    · intro x hx s hs
      by_cases hsx : s • x = 0
      · rw [hsx, hG0, real_inner_self_eq_norm_sq]
      · rw [hGx _ hsx, real_inner_self_eq_norm_sq, inner_smul_left, real_inner_self_eq_norm_sq]
        have hs0 : s ≠ 0 := by rintro rfl; simp at hsx
        have hx0 : x ≠ 0 := by rintro rfl; simp at hsx
        rw [norm_smul, Real.norm_eq_abs]
        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        have habs : |s| = s := abs_of_nonneg hs.1
        rw [habs]
        simp only [RCLike.conj_to_real]
        field_simp
        ring

end OMA.Aux221454

open OMA.Aux221454 in
theorem OMA.solution : type_of% @OMA.S_mo_221454.main := by
  intro n a f g ha hf hf0 hfpos hg hgsym hgpos
  constructor
  · intro hT
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact Or.inr (forward n hn a f g ha hf hf0 hfpos hgsym hT)
  · rintro (rfl | ⟨φ, ψ, c, hφψ, hc, hcd, hodd, hpb⟩)
    · exact tip_zero f g
    · exact backward n a f g ha hf φ ψ c hφψ hcd hodd hpb
