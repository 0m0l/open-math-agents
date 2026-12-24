import OMAReductions.R_mo_14303_R2

-- Step mo-14303.R2.H1: hypothesis H1 of reduction mo-14303.R2
-- Credit: @Stewasev

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def sawU (y : ℝ) : ℝ := 1 - |y - 2 * (⌊y / 2⌋ : ℤ) - 1|

private lemma sawU_nonneg (y : ℝ) : 0 ≤ sawU y := by
  unfold sawU
  have h1 : (⌊y / 2⌋ : ℝ) ≤ y / 2 := Int.floor_le (y / 2)
  have h2 : y / 2 < (⌊y / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y / 2)
  have habs : |y - 2 * (⌊y / 2⌋ : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma sawU_le_one (y : ℝ) : sawU y ≤ 1 := by
  unfold sawU
  linarith [abs_nonneg (y - 2 * (⌊y / 2⌋ : ℝ) - 1)]

private lemma sawU_eq_of_even {m : ℤ} (hm : Even m) {y : ℝ}
    (h1 : (m : ℝ) ≤ y) (h2 : y < (m : ℝ) + 1) : sawU y = y - m := by
  rcases hm with ⟨q, rfl⟩
  have hq : ⌊y / 2⌋ = q := by
    apply Int.floor_eq_iff.mpr
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  unfold sawU
  rw [hq]
  push_cast at h1 h2 ⊢
  rw [abs_of_neg (by linarith)]
  linarith

private lemma sawU_eq_of_odd {m : ℤ} (hm : Odd m) {y : ℝ}
    (h1 : (m : ℝ) ≤ y) (h2 : y < (m : ℝ) + 1) : sawU y = (m : ℝ) + 1 - y := by
  rcases hm with ⟨q, rfl⟩
  have hq : ⌊y / 2⌋ = q := by
    apply Int.floor_eq_iff.mpr
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  unfold sawU
  rw [hq]
  push_cast at h1 h2 ⊢
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma sawU_eq_on_Icc (m : ℤ) :
    EqOn sawU (fun y => if Even m then y - m else (m : ℝ) + 1 - y) (Icc (m : ℝ) ((m : ℝ) + 1)) := by
  intro y hy
  rcases hy.2.lt_or_eq with hlt | rfl
  · rcases Int.even_or_odd m with hm | hm
    · simp only [hm, ↓reduceIte]
      exact sawU_eq_of_even hm hy.1 hlt
    · simp only [Int.not_even_iff_odd.mpr hm, ↓reduceIte]
      exact sawU_eq_of_odd hm hy.1 hlt
  · have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; rfl
    rcases Int.even_or_odd m with hm | hm
    · simp only [hm, ↓reduceIte]
      have hm1 : Odd (m + 1) := hm.add_one
      rw [hcast, sawU_eq_of_odd hm1 le_rfl (by linarith)]
      push_cast; ring
    · simp only [Int.not_even_iff_odd.mpr hm, ↓reduceIte]
      have hm1 : Even (m + 1) := hm.add_one
      rw [hcast, sawU_eq_of_even hm1 le_rfl (by linarith)]

private lemma sawU_continuous : Continuous sawU := by
  have hcov : (⋃ m : ℤ, Icc (m : ℝ) ((m : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro y
    exact mem_iUnion.mpr ⟨⌊y⌋, Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  have hlf : LocallyFinite (fun m : ℤ => Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro y
    refine ⟨Ioo (y - 1) (y + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (finite_Icc (⌊y⌋ - 2) (⌊y⌋ + 2)).subset ?_
    rintro m ⟨s, hs, hnear⟩
    have hlow : (⌊y⌋ : ℝ) - 2 ≤ (m : ℝ) := by linarith [hs.2, hnear.1, Int.floor_le y]
    have hhigh : (m : ℝ) ≤ (⌊y⌋ : ℝ) + 2 := by linarith [hs.1, hnear.2, Int.lt_floor_add_one y]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
  refine hlf.continuous hcov (fun _ => isClosed_Icc) (fun m => ?_)
  refine ContinuousOn.congr ?_ (sawU_eq_on_Icc m)
  split_ifs
  · exact (continuous_id.sub continuous_const).continuousOn
  · exact (continuous_const.sub continuous_id).continuousOn

private lemma sawU_hasDerivAt (m : ℤ) {y : ℝ} (hy : y ∈ Ioo (m : ℝ) ((m : ℝ) + 1)) :
    HasDerivAt sawU ((-1 : ℝ) ^ m) y := by
  have hnhds : Ioo (m : ℝ) ((m : ℝ) + 1) ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
  rcases Int.even_or_odd m with hm | hm
  · have heq : sawU =ᶠ[𝓝 y] fun z => z - (m : ℝ) :=
      Filter.eventuallyEq_of_mem hnhds fun z hz => sawU_eq_of_even hm hz.1.le hz.2
    have hd : HasDerivAt (fun z : ℝ => z - (m : ℝ)) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (m : ℝ)
    rw [hm.neg_one_zpow]
    exact hd.congr_of_eventuallyEq heq
  · have heq : sawU =ᶠ[𝓝 y] fun z => (m : ℝ) + 1 - z :=
      Filter.eventuallyEq_of_mem hnhds fun z hz => sawU_eq_of_odd hm hz.1.le hz.2
    have hd : HasDerivAt (fun z : ℝ => (m : ℝ) + 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub ((m : ℝ) + 1)
    rw [hm.neg_one_zpow]
    exact hd.congr_of_eventuallyEq heq

private lemma acc_int_integrable {x : ℝ → ℝ} (hx : Continuous x) (s t : ℝ) :
    IntervalIntegrable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) volume s t := by
  have hmeas : Measurable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) :=
    (measurable_of_countable (fun z : ℤ => (-1 : ℝ) ^ z)).comp
      (Int.measurable_floor.add (Int.measurable_floor.comp hx.measurable))
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound (by simp [Real.volume_uIoc]) hmeas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun r => by simp [norm_zpow]

theorem OMA.solution : OMA.R_mo_14303_R2.H1 := by
  unfold OMA.R_mo_14303_R2.H1
  change ∀ (k : ℤ) (a b u : ℝ),
    0 < u → 2 * sawU (a + k) < u ^ 2 → a ≤ b →
    (∫ y in a..b, (Real.sqrt (u ^ 2 + 2 * (sawU (y + k) - sawU (a + k))))⁻¹) = 1 →
    ∃ x v : ℝ → ℝ,
      ContinuousOn x (Icc (k : ℝ) ((k : ℝ) + 1)) ∧
      ContinuousOn v (Icc (k : ℝ) ((k : ℝ) + 1)) ∧
      x k = a ∧ x ((k : ℝ) + 1) = b ∧ v k = u ∧
      v ((k : ℝ) + 1) = Real.sqrt (u ^ 2 + 2 * (sawU (b + k) - sawU (a + k))) ∧
      ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        x t = a + ∫ s in (k : ℝ)..t, v s ∧
        v t = u + ∫ s in (k : ℝ)..t, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)
  intro k a b u hu hE hab hint
  set c : ℝ := u ^ 2 - 2 * sawU (a + k)
  have hc_pos : 0 < c := by linarith
  let W : ℝ → ℝ := fun y => Real.sqrt (u ^ 2 + 2 * (sawU (y + k) - sawU (a + k)))
  have hW_rad_ge : ∀ y : ℝ, c ≤ u ^ 2 + 2 * (sawU (y + k) - sawU (a + k)) := fun y => by
    have := sawU_nonneg (y + k)
    linarith
  have hW_rad_le : ∀ y : ℝ, u ^ 2 + 2 * (sawU (y + k) - sawU (a + k)) ≤ c + 2 := fun y => by
    have := sawU_le_one (y + k)
    linarith
  have hW_rad_pos : ∀ y : ℝ, 0 < u ^ 2 + 2 * (sawU (y + k) - sawU (a + k)) := fun y =>
    lt_of_lt_of_le hc_pos (hW_rad_ge y)
  have hW_pos : ∀ y : ℝ, 0 < W y := fun y => Real.sqrt_pos.mpr (hW_rad_pos y)
  have hW_le : ∀ y : ℝ, W y ≤ Real.sqrt (c + 2) := fun y => Real.sqrt_le_sqrt (hW_rad_le y)
  have hW_cont : Continuous W := by
    refine Real.continuous_sqrt.comp ?_
    exact continuous_const.add (continuous_const.mul ((sawU_continuous.comp (continuous_id.add continuous_const)).sub continuous_const))
  have hWinv_cont : Continuous (fun y => (W y)⁻¹) :=
    hW_cont.inv₀ fun y => (hW_pos y).ne'
  let M : ℝ := (Real.sqrt (c + 2))⁻¹
  have hM_pos : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hWinv_ge : ∀ y : ℝ, M ≤ (W y)⁻¹ := fun y =>
    inv_anti₀ (hW_pos y) (hW_le y)
  let T : ℝ → ℝ := fun y => (k : ℝ) + ∫ z in a..y, (W z)⁻¹
  have hT_deriv : ∀ y : ℝ, HasDerivAt T (W y)⁻¹ y := fun y => by
    have h1 : HasDerivAt (fun y => ∫ z in a..y, (W z)⁻¹) (W y)⁻¹ y :=
      intervalIntegral.integral_hasDerivAt_right (hWinv_cont.intervalIntegrable a y)
        (hWinv_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hWinv_cont.continuousAt
    exact h1.const_add (k : ℝ)
  have hT_cont : Continuous T :=
    continuous_iff_continuousAt.mpr fun y => (hT_deriv y).continuousAt
  have hT_strict : StrictMono T :=
    strictMono_of_deriv_pos fun y => by
      rw [(hT_deriv y).deriv]
      exact inv_pos.mpr (hW_pos y)
  have hT_surj : Function.Surjective T := by
    intro t
    have hR : ∃ R : ℝ, 0 ≤ R ∧ (k : ℝ) - M * R ≤ t ∧ t ≤ (k : ℝ) + M * R := by
      refine ⟨(|t - (k : ℝ)| + 1) / M, by positivity, ?_, ?_⟩
      · have h1 : M * ((|t - (k : ℝ)| + 1) / M) = |t - (k : ℝ)| + 1 := mul_div_cancel₀ _ hM_pos.ne'
        rw [h1]
        have := neg_abs_le (t - (k : ℝ))
        linarith
      · have h1 : M * ((|t - (k : ℝ)| + 1) / M) = |t - (k : ℝ)| + 1 := mul_div_cancel₀ _ hM_pos.ne'
        rw [h1]
        have := le_abs_self (t - (k : ℝ))
        linarith
    rcases hR with ⟨R, hR0, hlo, hhi⟩
    have hT_hi : (k : ℝ) + M * R ≤ T (a + R) := by
      have hmono := intervalIntegral.integral_mono_on (a := a) (b := a + R) (by linarith)
        (intervalIntegrable_const (μ := volume)) (hWinv_cont.intervalIntegrable _ _) (fun z _ => hWinv_ge z)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      dsimp only [T]
      linarith
    have hT_lo : T (a - R) ≤ (k : ℝ) - M * R := by
      have hmono := intervalIntegral.integral_mono_on (a := a - R) (b := a) (by linarith)
        (intervalIntegrable_const (μ := volume)) (hWinv_cont.intervalIntegrable _ _) (fun z _ => hWinv_ge z)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsymm : ∫ z in a..(a - R), (W z)⁻¹ = - ∫ z in (a - R)..a, (W z)⁻¹ :=
        intervalIntegral.integral_symm _ _
      dsimp only [T]
      linarith
    have hmem : t ∈ Icc (T (a - R)) (T (a + R)) := ⟨le_trans hT_lo hlo, le_trans hhi hT_hi⟩
    rcases intermediate_value_Icc (by linarith : a - R ≤ a + R) hT_cont.continuousOn hmem with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective T hT_strict hT_surj
  let x : ℝ → ℝ := e.symm
  let v : ℝ → ℝ := fun t => W (x t)
  have hx_cont : Continuous x := e.symm.toHomeomorph.continuous
  have hx_strict : StrictMono x := e.symm.strictMono
  have hv_cont : Continuous v := hW_cont.comp hx_cont
  have hTa : T a = k := by simp [T]
  have hTb : T b = (k : ℝ) + 1 := by simp [T, W, hint]
  have hxk : x k = a := by
    have : e a = k := hTa
    rw [← this]
    exact e.symm_apply_apply a
  have hxk1 : x ((k : ℝ) + 1) = b := by
    have : e b = (k : ℝ) + 1 := hTb
    rw [← this]
    exact e.symm_apply_apply b
  have hvk : v k = u := by
    dsimp only [v, W]
    rw [hxk, sub_self, mul_zero, add_zero, Real.sqrt_sq hu.le]
  have hvk1 : v ((k : ℝ) + 1) = Real.sqrt (u ^ 2 + 2 * (sawU (b + k) - sawU (a + k))) := by
    dsimp only [v, W]
    rw [hxk1]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (v t) t := fun t => by
    have h1 := HasDerivAt.of_local_left_inverse hx_cont.continuousAt (hT_deriv (x t))
      (inv_ne_zero (hW_pos (x t)).ne') (Filter.Eventually.of_forall fun s => e.apply_symm_apply s)
    simpa [v, inv_inv] using h1
  have h_slab : ∀ (m : ℤ) (p q : ℝ), (k : ℝ) ≤ p → p ≤ q → q ≤ (k : ℝ) + 1 →
      (∀ s ∈ Ioo p q, (m : ℝ) < x s + k ∧ x s + k < (m : ℝ) + 1) →
      (∫ s in p..q, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) = v q - v p := by
    intro m p q hkp hpq hqk1 hrange
    rcases hpq.eq_or_lt with rfl | hlt
    · simp
    · have hcongr : ∀ s ∈ Ioo p q, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋) = (-1 : ℝ) ^ m := by
        intro s hs
        have hfl_s : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hfl_x : ⌊x s⌋ = m - k := by
          apply Int.floor_eq_iff.mpr
          have hr := hrange s hs
          push_cast
          constructor <;> linarith
        rw [hfl_s, hfl_x, add_sub_cancel]
      have hint_eq : (∫ s in p..q, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) = (q - p) * (-1 : ℝ) ^ m := by
        rw [intervalIntegral.integral_of_le hlt.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
            MeasureTheory.setIntegral_const, smul_eq_mul]
        simp [Real.volume_real_Ioo_of_le hlt.le]
      have hv_deriv : ∀ s ∈ Ioo p q, HasDerivAt v ((-1 : ℝ) ^ m) s := by
        intro s hs
        have hr := hrange s hs
        have h1 : HasDerivAt (fun s => x s + (k : ℝ)) (v s) s := (hx_deriv s).add_const (k : ℝ)
        have h2 : HasDerivAt (fun s => sawU (x s + (k : ℝ))) ((-1 : ℝ) ^ m * v s) s :=
          HasDerivAt.comp (h₂ := sawU) s (sawU_hasDerivAt m hr) h1
        have h3 : HasDerivAt (fun s => u ^ 2 + 2 * (sawU (x s + (k : ℝ)) - sawU (a + k)))
            (2 * ((-1 : ℝ) ^ m * v s)) s :=
          ((h2.sub_const (sawU (a + k))).const_mul 2).const_add (u ^ 2)
        have h4 : HasDerivAt v (2 * ((-1 : ℝ) ^ m * v s) / (2 * v s)) s :=
          h3.sqrt (hW_rad_pos (x s)).ne'
        have hvne : v s ≠ 0 := (hW_pos (x s)).ne'
        have hsimp : 2 * ((-1 : ℝ) ^ m * v s) / (2 * v s) = (-1 : ℝ) ^ m := by
          field_simp [hvne]
        rwa [hsimp] at h4
      let g : ℝ → ℝ := fun s => v s - (-1 : ℝ) ^ m * s
      have hg_cont : ContinuousOn g (Icc p q) :=
        (hv_cont.sub (continuous_const.mul continuous_id)).continuousOn
      have hg_deriv : ∀ s ∈ Ioo p q, HasDerivAt g 0 s := fun s hs => by
        have h1 : HasDerivAt (fun s => v s - (-1 : ℝ) ^ m * s) (((-1 : ℝ) ^ m) - ((-1 : ℝ) ^ m) * 1) s :=
          (hv_deriv s hs).sub ((hasDerivAt_id s).const_mul ((-1 : ℝ) ^ m))
        simpa [g] using h1
      have hg_eq : g q = g p := by
        by_contra hne
        rcases exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hg_cont hg_deriv with ⟨c0, _, hc0⟩
        have : g q - g p = 0 := by
          have hpos : q - p ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact (div_eq_zero_iff.mp hc0.symm).resolve_right hpos
        exact hne (sub_eq_zero.mp this)
      have hv_diff : v q - v p = (q - p) * (-1 : ℝ) ^ m := by
        dsimp only [g] at hg_eq
        linarith
      rw [hint_eq, hv_diff]
  have h_ind : ∀ (n : ℕ) (p q : ℝ), (k : ℝ) ≤ p → p ≤ q → q ≤ (k : ℝ) + 1 →
      (⌊x q + k⌋ - ⌊x p + k⌋).toNat = n →
      (∫ s in p..q, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) = v q - v p := by
    intro n
    induction n with
    | zero =>
      intro p q hkp hpq hqk1 hn
      have hle : ⌊x p + k⌋ ≤ ⌊x q + k⌋ := Int.floor_mono (by linarith [hx_strict.monotone hpq])
      have heq : ⌊x p + k⌋ = ⌊x q + k⌋ := by omega
      apply h_slab ⌊x p + k⌋ p q hkp hpq hqk1
      intro s hs
      have h1 : (⌊x p + k⌋ : ℝ) ≤ x p + k := Int.floor_le _
      have h2 : x p < x s := hx_strict hs.1
      have h3 : x s < x q := hx_strict hs.2
      have h4 : x q + k < (⌊x q + k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [← heq] at h4
      exact ⟨by linarith, by linarith⟩
    | succ n ih =>
      intro p q hkp hpq hqk1 hn
      have hle : ⌊x p + k⌋ ≤ ⌊x q + k⌋ := Int.floor_mono (by linarith [hx_strict.monotone hpq])
      have hlt_fl : ⌊x p + k⌋ < ⌊x q + k⌋ := by omega
      set m : ℤ := ⌊x p + k⌋
      let s1 : ℝ := T ((m + 1 : ℤ) - k)
      have hxs1 : x s1 = ((m + 1 : ℤ) : ℝ) - k := e.symm_apply_apply _
      have hxp_lt : x p < ((m + 1 : ℤ) : ℝ) - k := by
        have := Int.lt_floor_add_one (x p + k)
        push_cast
        linarith
      have hxq_ge : ((m + 1 : ℤ) : ℝ) - k ≤ x q := by
        have h1 : ((m + 1 : ℤ) : ℝ) ≤ (⌊x q + k⌋ : ℝ) := by exact_mod_cast hlt_fl
        have h2 : (⌊x q + k⌋ : ℝ) ≤ x q + k := Int.floor_le _
        linarith
      have hTx : ∀ t, T (x t) = t := fun t => e.apply_symm_apply t
      have hp_lt_s1 : p < s1 := by
        have h1 : T (x p) < T (((m + 1 : ℤ) : ℝ) - k) := hT_strict hxp_lt
        rwa [hTx p] at h1
      have hs1_le_q : s1 ≤ q := by
        have h1 : T (((m + 1 : ℤ) : ℝ) - k) ≤ T (x q) := hT_strict.monotone hxq_ge
        rwa [hTx q] at h1
      have hpart1 : (∫ s in p..s1, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) = v s1 - v p := by
        apply h_slab m p s1 hkp hp_lt_s1.le (le_trans hs1_le_q hqk1)
        intro s hs
        have h1 : (m : ℝ) ≤ x p + k := Int.floor_le _
        have h2 : x p < x s := hx_strict hs.1
        have h3 : x s < x s1 := hx_strict hs.2
        have h4 : x s1 + k = (m : ℝ) + 1 := by rw [hxs1]; push_cast; ring
        exact ⟨by linarith, by linarith⟩
      have hfl_s1 : ⌊x s1 + k⌋ = m + 1 := by
        have h4 : x s1 + k = ((m + 1 : ℤ) : ℝ) := by rw [hxs1]; ring
        rw [h4, Int.floor_intCast]
      have hpart2 : (∫ s in s1..q, (-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) = v q - v s1 := by
        apply ih s1 q (le_trans hkp hp_lt_s1.le) hs1_le_q hqk1
        rw [hfl_s1]
        omega
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (acc_int_integrable hx_cont p s1) (acc_int_integrable hx_cont s1 q)
      linarith
  refine ⟨x, v, hx_cont.continuousOn, hv_cont.continuousOn, hxk, hxk1, hvk, hvk1, ?_⟩
  intro t ht
  constructor
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := x) (f' := v) (a := (k : ℝ)) (b := t)
      (fun s _ => hx_deriv s) (hv_cont.intervalIntegrable _ _)
    rw [hxk] at hftc
    linarith
  · have hv_int := h_ind (⌊x t + k⌋ - ⌊x k + k⌋).toNat k t le_rfl ht.1 ht.2 rfl
    rw [hvk] at hv_int
    linarith
