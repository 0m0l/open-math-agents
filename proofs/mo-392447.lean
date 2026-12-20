import OMAStatements.S_mo_392447

open Filter Topology
open OMA.S_mo_392447

namespace OMA.P_mo_392447

noncomputable def p (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
noncomputable def q (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1 / 2)
noncomputable def w (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)

noncomputable def site (k : ℕ) : ℝ :=
  if k % 2 = 0 then p (k / 2) else q (k / 2)

noncomputable def mass (k : ℕ) : ℝ :=
  if k % 2 = 0 then w (k / 2) else -w (k / 2)

private lemma site_even (n : ℕ) : site (2 * n) = p n := by
  unfold site
  rw [if_pos (by omega), show (2 * n) / 2 = n by omega]

private lemma site_odd (n : ℕ) : site (2 * n + 1) = q n := by
  unfold site
  rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

private lemma mass_even (n : ℕ) : mass (2 * n) = w n := by
  unfold mass
  rw [if_pos (by omega), show (2 * n) / 2 = n by omega]

private lemma mass_odd (n : ℕ) : mass (2 * n + 1) = -w n := by
  unfold mass
  rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

private lemma p_pos (n : ℕ) : 0 < p n := by unfold p; positivity
private lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

private lemma w_pos (n : ℕ) : 0 < w n := by
  unfold w
  exact sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

private lemma site_pos (k : ℕ) : 0 < site k := by
  unfold site
  split
  · exact p_pos _
  · exact q_pos _

private lemma mass_ne (k : ℕ) : mass k ≠ 0 := by
  unfold mass
  split
  · exact (w_pos _).ne'
  · exact neg_ne_zero.mpr (w_pos _).ne'

private lemma p_inj : Function.Injective p := by
  intro m n h
  unfold p at h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have e := (div_eq_div_iff hm hn).mp h
  have e' : (m : ℝ) = n := by linarith
  exact_mod_cast e'

private lemma q_inj : Function.Injective q := by
  intro m n h
  unfold q at h
  have hm : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have e := (div_eq_div_iff hm hn).mp h
  have e' : (m : ℝ) = n := by linarith
  exact_mod_cast e'

private lemma p_ne_q (m n : ℕ) : p m ≠ q n := by
  intro h
  unfold p q at h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have e := (div_eq_div_iff hm hn).mp h
  have e' : (2 : ℝ) * n + 1 = 4 * m + 4 := by linarith
  have e'' : 2 * n + 1 = 4 * m + 4 := by exact_mod_cast e'
  omega

private lemma site_inj : Function.Injective site := by
  intro i j h
  unfold site at h
  split at h <;> split at h
  · have := p_inj h
    omega
  · exact (p_ne_q _ _ h).elim
  · exact (p_ne_q _ _ h.symm).elim
  · have := q_inj h
    omega

noncomputable def lowerIndex (t : ℝ) : ℕ := ⌈1 / t - 1⌉₊
noncomputable def upperIndex (t : ℝ) : ℕ := ⌈2 / t - 1 / 2⌉₊

private lemma p_le_iff {t : ℝ} (ht : 0 < t) (n : ℕ) :
    p n ≤ t ↔ lowerIndex t ≤ n := by
  rw [p, lowerIndex, Nat.ceil_le, div_le_iff₀ (by positivity), sub_le_iff_le_add,
    div_le_iff₀ ht, mul_comm]

private lemma q_le_iff {t : ℝ} (ht : 0 < t) (n : ℕ) :
    q n ≤ t ↔ upperIndex t ≤ n := by
  rw [q, upperIndex, Nat.ceil_le, div_le_iff₀ (by positivity), sub_le_iff_le_add,
    div_le_iff₀ ht, mul_comm]

private lemma lower_le_upper {t : ℝ} (ht : 0 < t) : lowerIndex t ≤ upperIndex t := by
  apply Nat.ceil_mono
  have : 0 < 1 / t := by positivity
  rw [show (2 : ℝ) / t = 2 * (1 / t) by ring]
  linarith

noncomputable def g (t : ℝ) : ℝ :=
  if 0 < t then Real.log ((upperIndex t : ℝ) + 1) -
    Real.log ((lowerIndex t : ℝ) + 1) else 0

private lemma heaviside_at (s t : ℝ) : heaviside (t - s) = if s ≤ t then 1 else 0 := by
  simp only [heaviside, sub_nonneg]

private lemma even_sum (t : ℝ) (N : ℕ) :
    partialSum site mass t (2 * N) =
      ∑ n ∈ Finset.range N, (w n * heaviside (t - p n) - w n * heaviside (t - q n)) := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
    simp only [partialSum, Finset.sum_range_succ, site_even, site_odd, mass_even, mass_odd]
    rw [show ∑ x ∈ Finset.range (2 * N), mass x * heaviside (t - site x) =
      ∑ n ∈ Finset.range N, (w n * heaviside (t - p n) - w n * heaviside (t - q n)) from ih]
    ring

private lemma sum_w (N : ℕ) :
    ∑ n ∈ Finset.range N, w n = Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, w]
    push_cast
    ring_nf

private lemma sum_cut (A N : ℕ) (hA : A ≤ N) :
    ∑ n ∈ Finset.range N, (if n < A then w n else 0) =
      ∑ n ∈ Finset.range A, w n := by
  refine (Finset.sum_subset (Finset.range_mono hA) ?_).symm.trans ?_
  · intro n _ hn
    simp [Finset.mem_range] at hn
    simp [not_lt.mpr hn]
  · exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]

private lemma even_stable {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : upperIndex t ≤ N) :
    partialSum site mass t (2 * N) = g t := by
  rw [even_sum, g, if_pos ht]
  simp only [heaviside_at, p_le_iff ht, q_le_iff ht, mul_ite, mul_one, mul_zero]
  have hfun (n : ℕ) :
      (if lowerIndex t ≤ n then w n else 0) - (if upperIndex t ≤ n then w n else 0) =
      (if n < upperIndex t then w n else 0) - (if n < lowerIndex t then w n else 0) := by
    by_cases hp : lowerIndex t ≤ n <;> by_cases hq : upperIndex t ≤ n <;>
      simp [hp, hq, not_lt.mpr, not_le.mp]
  simp only [hfun, Finset.sum_sub_distrib]
  rw [sum_cut _ _ hN, sum_cut _ _ ((lower_le_upper ht).trans hN), sum_w, sum_w]

private lemma sum_nonpos {t : ℝ} (ht : t ≤ 0) (N : ℕ) :
    partialSum site mass t N = 0 := by
  unfold partialSum
  apply Finset.sum_eq_zero
  intro k _
  simp [heaviside_at, not_le.mpr (ht.trans_lt (site_pos k))]

private lemma w_limit : Tendsto w atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h
  rw [Real.log_one] at hl
  refine hl.congr fun n => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 2 ≠ 0 := by positivity
  change Real.log (1 + 1 / ((n : ℝ) + 1)) = w n
  rw [show 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) by
    field_simp; ring]
  exact Real.log_div hn' hn

private lemma partial_limit (t : ℝ) :
    Tendsto (partialSum site mass t) atTop (𝓝 (g t)) := by
  by_cases ht : 0 < t
  · have hw := w_limit
    rw [Metric.tendsto_atTop] at hw ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hw ε hε
    refine ⟨2 * max (upperIndex t) K, fun m hm => ?_⟩
    let n := m / 2
    have hn : max (upperIndex t) K ≤ n := by dsimp [n]; omega
    have he := even_stable ht ((le_max_left _ _).trans hn)
    by_cases h : m % 2 = 0
    · have e : m = 2 * n := by dsimp [n]; omega
      rw [e, he, dist_self]
      exact hε
    · have e : m = 2 * n + 1 := by dsimp [n]; omega
      have hp : p n ≤ t := (p_le_iff ht _).2 ((lower_le_upper ht).trans
        ((le_max_left _ _).trans hn))
      have ho : partialSum site mass t (2 * n + 1) =
          partialSum site mass t (2 * n) + w n := by
        simp [partialSum, Finset.sum_range_succ, site_even, mass_even, heaviside_at, hp]
      rw [e, ho, he, Real.dist_eq, add_sub_cancel_left]
      simpa [Real.dist_eq] using hK n ((le_max_right _ _).trans hn)
  · rw [g, if_neg ht]
    exact tendsto_const_nhds.congr fun N => (sum_nonpos (le_of_not_gt ht) N).symm

private lemma scaled_ceil_limit (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => ((⌈c / t - d⌉₊ : ℝ) + 1) * t) (𝓝[>] 0) (𝓝 c) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlin (b : ℝ) : Tendsto (fun t : ℝ => c + b * t) (𝓝[>] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hid.const_mul b)
  refine (hlin (1 - d)).squeeze' (hlin (2 - d)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (c / t - d)) ht'.le
    rw [sub_mul, div_mul_cancel₀ _ ht'.ne'] at h
    linarith
  · have hδ : 0 < c / (d + 1) := by positivity
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht hsmall
    have ht' : 0 < t := ht
    have hh : d ≤ c / t := by
      rw [le_div_iff₀ ht']
      have h := (lt_div_iff₀ (show 0 < d + 1 by positivity)).mp hsmall
      nlinarith
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (sub_nonneg.mpr hh)).le ht'.le
    rw [add_mul, sub_mul, div_mul_cancel₀ _ ht'.ne'] at h
    linarith

private lemma g_right_zero : Tendsto g (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hp : Tendsto (fun t => ((lowerIndex t : ℝ) + 1) * t) (𝓝[>] 0) (𝓝 1) :=
    scaled_ceil_limit 1 1 (by norm_num) (by norm_num)
  have hq : Tendsto (fun t => ((upperIndex t : ℝ) + 1) * t) (𝓝[>] 0) (𝓝 2) :=
    scaled_ceil_limit 2 (1 / 2) (by norm_num) (by norm_num)
  have hr := hq.div hp (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hr
  refine ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have ht' : 0 < t := ht
  change Real.log ((((upperIndex t : ℝ) + 1) * t) /
    (((lowerIndex t : ℝ) + 1) * t)) = g t
  rw [mul_div_mul_right _ _ ht'.ne', g, if_pos ht',
    Real.log_div (by positivity) (by positivity)]

noncomputable def f (t : ℝ) : ℝ :=
  g t - if 0 < t then Real.log 2 else 0

private lemma f_nonpos {t : ℝ} (ht : t ≤ 0) : f t = 0 := by
  simp [f, g, not_lt.mpr ht]

private lemma f_zero_cont : ContinuousAt f 0 := by
  rw [continuousAt_iff_continuous_left'_right']
  have hz : f 0 = 0 := f_nonpos le_rfl
  constructor
  · change Tendsto f (𝓝[<] 0) (𝓝 (f 0))
    rw [hz]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))] with t ht
    exact (f_nonpos (le_of_lt ht)).symm
  · change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [hz]
    have h := g_right_zero.sub (tendsto_const_nhds (x := Real.log 2))
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact (by simp [f, if_pos (show 0 < t from ht)])

noncomputable def strictSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, if site k < t then mass k else 0

private lemma partial_right (t : ℝ) (N : ℕ) :
    (fun s => partialSum site mass s N) =ᶠ[𝓝[>] t]
      (fun _ => partialSum site mass t N) := by
  have he : ∀ᶠ s in 𝓝[>] t, ∀ k ∈ Finset.range N, (site k ≤ s) = (site k ≤ t) := by
    apply (eventually_all_finset _).2
    intro k _
    by_cases h : site k ≤ t
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi t)] with s hs
      exact propext ⟨fun _ => h, fun _ => h.trans (le_of_lt hs)⟩
    · filter_upwards [(eventually_lt_nhds (lt_of_not_ge h)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi t))] with s hs
      simp [h, not_le.mpr hs]
  filter_upwards [he] with s hs
  simp only [partialSum, heaviside_at]
  exact Finset.sum_congr rfl fun k hk => by simp only [hs k hk]

private lemma partial_left (t : ℝ) (N : ℕ) :
    (fun s => partialSum site mass s N) =ᶠ[𝓝[<] t] (fun _ => strictSum t N) := by
  have he : ∀ᶠ s in 𝓝[<] t, ∀ k ∈ Finset.range N, (site k ≤ s) = (site k < t) := by
    apply (eventually_all_finset _).2
    intro k _
    by_cases h : site k < t
    · filter_upwards [(eventually_gt_nhds h).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio t))] with s hs
      simp [h, le_of_lt hs]
    · filter_upwards [self_mem_nhdsWithin (s := Set.Iio t)] with s hs
      have h' : s < site k := (show s < t from hs).trans_le (le_of_not_gt h)
      simp [h, not_le.mpr h']
  filter_upwards [he] with s hs
  simp only [partialSum, heaviside_at, strictSum]
  exact Finset.sum_congr rfl fun k hk => by simp only [hs k hk, mul_ite, mul_one, mul_zero]

private lemma partial_diff (t : ℝ) (N : ℕ) :
    partialSum site mass t N - strictSum t N =
      ∑ k ∈ Finset.range N, if site k = t then mass k else 0 := by
  simp only [partialSum, heaviside_at, strictSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (site k) t with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

private lemma f_local {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ∃ N ≥ M, (fun s => partialSum site mass s (2 * N) - Real.log 2) =ᶠ[𝓝 t] f ∧
      f t = partialSum site mass t (2 * N) - Real.log 2 := by
  let N := max (upperIndex (t / 2)) M
  have hhalf : 0 < t / 2 := by positivity
  have hq : q N ≤ t / 2 := (q_le_iff hhalf _).2 (le_max_left _ _)
  have htN : upperIndex t ≤ N := (q_le_iff ht _).1 (hq.trans (by linarith))
  refine ⟨N, le_max_right _ _, ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith)] with s hs
    have hs' : 0 < s := hhalf.trans hs
    have hsN : upperIndex s ≤ N := (q_le_iff hs' _).1 (hq.trans hs.le)
    simp only [f, if_pos hs', even_stable hs' hsN]
  · simp only [f, if_pos ht, even_stable ht htN]

private lemma f_limits {t : ℝ} {N : ℕ}
    (he : (fun s => partialSum site mass s (2 * N) - Real.log 2) =ᶠ[𝓝 t] f)
    (hv : f t = partialSum site mass t (2 * N) - Real.log 2) :
    Tendsto f (𝓝[<] t) (𝓝 (strictSum t (2 * N) - Real.log 2)) ∧
      Tendsto f (𝓝[>] t) (𝓝 (f t)) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [partial_left t (2 * N), he.filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio t))] with s hs hs'
    rw [← hs', hs]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [partial_right t (2 * N), he.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi t))] with s hs hs'
    rw [← hs', hs, hv]

private lemma f_jump (k : ℕ) : HasJump f (site k) (mass k) := by
  obtain ⟨N, hN, he, hv⟩ := f_local (site_pos k) (k + 1)
  have hd := partial_diff (site k) (2 * N)
  have hsum : (∑ i ∈ Finset.range (2 * N), if site i = site k then mass i else 0) =
      mass k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      exact if_neg (fun h => hik (site_inj h))
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim
  rw [hsum] at hd
  have hl : strictSum (site k) (2 * N) - Real.log 2 = f (site k) - mass k := by
    linarith
  simpa only [HasJump, hl] using f_limits he hv

private lemma f_cont_of_not_site {t : ℝ} (ht : t ∉ Set.range site) : ContinuousAt f t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hv := f_nonpos h.le
    change Tendsto f (𝓝 t) (𝓝 (f t))
    rw [hv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_nhds h] with s hs
    exact (f_nonpos hs.le).symm
  · exact f_zero_cont
  · obtain ⟨N, _, he, hv⟩ := f_local h 0
    have hd := partial_diff t (2 * N)
    have hz : (∑ i ∈ Finset.range (2 * N), if site i = t then mass i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun hi => ht ⟨i, hi⟩)
    rw [hz] at hd
    have hl : strictSum t (2 * N) - Real.log 2 = f t := by linarith
    exact continuousAt_iff_continuous_left'_right'.2 (by simpa only [ContinuousWithinAt, hl] using f_limits he hv)

private lemma g_eq (t : ℝ) : f t + (if 0 < t then Real.log 2 else 0) = g t := by
  unfold f
  ring

end OMA.P_mo_392447

theorem OMA.solution : type_of% @OMA.S_mo_392447.main := by
  open OMA.P_mo_392447 in
  refine ⟨site, mass, f, site_inj, fun k => ⟨site_pos k, mass_ne k, f_jump k⟩,
    fun _ ht => f_cont_of_not_site ht, ?_⟩
  intro t
  rw [g_eq]
  exact partial_limit t
