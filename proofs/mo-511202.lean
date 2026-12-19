import OMAStatements.S_mo_511202

open OMA.S_mo_511202
open Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511202.main) := by
  intro h
  have he := (h 1 (-1) 1 (by norm_num)).mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨U, H, hU, hc, h0, ha, ⟨q, hq, hn⟩, hpde⟩ := he
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let r := min (d / 2) 1
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrd : r < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let K : Set (ℝ × ℝ) := {p | p.1 ≤ r ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2}
  have hk0 : (0, 0) ∈ K := by
    change (0 : ℝ) ≤ r ∧ 0 ≤ 0 ∧ 0 ≤ 0 + 0
    exact ⟨hr.le, le_rfl, by norm_num⟩
  have hkball : K ⊆ Metric.closedBall (0, 0) r := by
    intro p hp
    change p.1 ≤ r ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2 at hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖p - (0 : ℝ × ℝ)‖ ≤ r
    rw [sub_zero, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨abs_le.mpr ⟨by linarith [hp.2.1, hp.2.2], hp.1⟩,
      abs_le.mpr ⟨by linarith [hp.1, hp.2.2], by linarith [hp.2.1]⟩⟩
  have hkU : K ⊆ U := fun p hp =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (hkball hp)) hrd))
  have hkclosed : IsClosed K := by
    exact (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  have hkcompact := (isCompact_closedBall ((0, 0) : ℝ × ℝ) r).of_isClosed_subset hkclosed hkball
  let L : ℝ × ℝ → ℝ := fun p => p.1 + (p.1 + p.2)
  let V : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2 ^ 2, p.2 ^ 2 - (p.1 + p.2))
  have hv (p : ℝ × ℝ) (hp : p ∈ K) : V p ∈ posTangentConeAt K p := by
    change p.1 ≤ r ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2 at hp
    have hy : -1 ≤ p.2 := by linarith [hp.1, hp.2.2]
    have hy2 : p.2 ^ 2 ≤ -p.2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hp.2.1) (show 0 ≤ 1 + p.2 by linarith)]
    apply mem_posTangentConeAt_of_frequently_mem
    apply Filter.Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    change p.1 + t * (-p.2 ^ 2) ≤ r ∧
      p.2 + t * (p.2 ^ 2 - (p.1 + p.2)) ≤ 0 ∧
      0 ≤ p.1 + t * (-p.2 ^ 2) + (p.2 + t * (p.2 ^ 2 - (p.1 + p.2)))
    have ha1 : 0 ≤ t * p.2 ^ 2 := mul_nonneg ht.1.le (sq_nonneg _)
    have ha2 : 0 ≤ t * (p.1 + p.2) := mul_nonneg ht.1.le hp.2.2
    have ha3 : 0 ≤ (1-t) * (p.1 + p.2) := mul_nonneg (by linarith [ht.2]) hp.2.2
    have ha4 := mul_le_mul_of_nonneg_left hy2 ht.1.le
    have ha5 := mul_nonneg (show 0 ≤ 1-t by linarith [ht.2]) (neg_nonneg.mpr hp.2.1)
    exact ⟨by linarith [hp.1], by nlinarith, by linarith⟩
  have heq (p : ℝ × ℝ) (hp : p ∈ K) : fderiv ℝ H p (V p) = 0 := by
    have hvec : V p = (-p.2 ^ 2) • ((1,0) : ℝ × ℝ) +
        (p.2 ^ 2 - (p.1 + p.2)) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [V]
    rw [hvec, map_add, map_smul, map_smul]
    have hh := hpde p (hkU hp)
    simp only [neg_mul, one_mul] at hh
    simp only [smul_eq_mul]
    linarith
  have hL (p : ℝ × ℝ) (hp : p ∈ K) (hp0 : p ≠ (0,0)) :
      (V p).1 + ((V p).1 + (V p).2) < 0 := by
    change p.1 ≤ r ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2 at hp
    change -p.2 ^ 2 + (-p.2 ^ 2 + (p.2 ^ 2 - (p.1 + p.2))) < 0
    by_contra! hh
    have hy : p.2 = 0 := by nlinarith [sq_nonneg p.2]
    have hx : p.1 = 0 := by nlinarith [hp.2.2]
    exact hp0 (Prod.ext hx hy)
  have hm (e : ℝ) (he : 0 < e) (p : ℝ × ℝ) (hp : p ∈ K) :
      (H p - H (0,0)) ^ 2 ≤ e * L p := by
    let F : ℝ × ℝ → ℝ := fun x => (H x - H (0,0)) ^ 2 - e * L x
    have hcont : ContinuousOn H K := fun x hx =>
      (ha x (hkU hx)).continuousAt.continuousWithinAt
    have hF : ContinuousOn F K := by
      dsimp [F, L]
      fun_prop
    obtain ⟨a, hka, hmax⟩ := hkcompact.exists_isMaxOn ⟨_, hk0⟩ hF
    have hzero : a = (0,0) := by
      by_contra hne
      have hh := (ha a (hkU hka)).differentiableAt.hasFDerivAt
      have hD := ((hh.sub_const (H (0,0))).pow 2).sub
        ((hasFDerivAt_fst.add (hasFDerivAt_fst.add hasFDerivAt_snd)).const_mul e)
      have hd := hmax.localize.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt (hv a hka)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, heq a hka, mul_zero, zero_sub] at hd
      change -(e * ((V a).1 + ((V a).1 + (V a).2))) ≤ 0 at hd
      have := mul_neg_of_pos_of_neg he (hL a hka hne)
      linarith
    have hb := hmax hp
    rw [hzero] at hb
    change (H p - H (0,0)) ^ 2 - e * L p ≤
      (H (0,0) - H (0,0)) ^ 2 - e * L (0,0) at hb
    simp [L] at hb
    linarith
  have hconst (p : ℝ × ℝ) (hp : p ∈ K) : H p = H (0,0) := by
    by_contra hn'
    have hs : 0 < (H p - H (0,0)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn')
    let e := (H p - H (0,0)) ^ 2 / (|L p| + 1)
    have he : 0 < e := div_pos hs (by positivity)
    have hb := hm e he p hp
    dsimp [e] at hb
    have hden : 0 < |L p| + 1 := by positivity
    have hmul := (le_div_iff₀ hden).mp (show (H p - H (0,0)) ^ 2 ≤
        ((H p - H (0,0)) ^ 2 * L p) / (|L p| + 1) by
          rwa [div_mul_eq_mul_div] at hb)
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (le_abs_self (L p)))]
  let b : ℝ × ℝ := (r/2, -r/4)
  have hb : b ∈ K := by dsimp [b, K]; exact ⟨by linarith, by linarith, by linarith⟩
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < r ∧ p.2 < 0 ∧ 0 < p.1+p.2} :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
  have hnb : {p : ℝ × ℝ | p.1 < r ∧ p.2 < 0 ∧ 0 < p.1+p.2} ∈ 𝓝 b := by
    apply hopen.mem_nhds
    dsimp [b]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hev : H =ᶠ[𝓝 b] fun _ => H (0,0) := by
    filter_upwards [hnb] with p hp
    exact hconst p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  exact hn (ha.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hc (hkU hb) hev hq)
