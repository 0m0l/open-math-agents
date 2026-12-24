import OMAStatements.S_mo_436662

-- Problem: Gottfried Helms' tetra-eta series (MathOverflow 436662)
-- Upstream: formal-conjectures statements/mo-436662.lean (declaration OMA.S_mo_436662.main)
-- Credit: @yhay81
-- n^(n^x) = exp (log n / n^(-x)) → 1; log t / t^(-x) is antitone for t ≥ exp (1/(-x)), so
-- the alternating series of n^(n^x) - 1 converges; Abel's limit theorem plus the geometric
-- series give the Abel limit.

open Filter Topology Finset

namespace OMA.P436662

open OMA.S_mo_436662

/-- The exponent `log t / t^a`. -/
noncomputable def g (a t : ℝ) : ℝ := Real.log t / t ^ a

theorem term_eq (x : ℝ) (n : ℕ) (hn : 0 < n) :
    term x n = Real.exp (g (-x) n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold term g
  rw [Real.rpow_def_of_pos hpos, Real.rpow_neg hpos.le, div_inv_eq_mul]

theorem g_tendsto (a : ℝ) (ha : 0 < a) : Tendsto (g a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero

theorem term_tendsto (x : ℝ) (hx : x < 0) : Tendsto (term x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (g (-x) n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp
      ((g_tendsto (-x) (by linarith)).comp tendsto_natCast_atTop_atTop)
    rw [Real.exp_zero] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (term_eq x n hn).symm

/-- `b n = (n+1)^((n+1)^x) - 1`. -/
noncomputable def b (x : ℝ) (n : ℕ) : ℝ := term x (n + 1) - 1

theorem b_tendsto (x : ℝ) (hx : x < 0) : Tendsto (b x) atTop (𝓝 0) := by
  have := ((term_tendsto x hx).comp (tendsto_add_atTop_nat 1)).sub_const 1
  rw [sub_self] at this
  exact this

theorem b_bdd (x : ℝ) (hx : x < 0) : ∃ C, ∀ n, |b x n| ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (b_tendsto x hx)).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

theorem b_antitone (x : ℝ) (hx : x < 0) :
    Antitone fun k : ℕ => b x (⌈Real.exp (-x)⁻¹⌉₊ + k) := by
  set N := ⌈Real.exp (-x)⁻¹⌉₊
  intro k l hkl
  have hle : ∀ m : ℕ, Real.exp (-x)⁻¹ ≤ ((N + m + 1 : ℕ) : ℝ) := by
    intro m
    calc Real.exp (-x)⁻¹ ≤ N := Nat.le_ceil _
      _ ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + m + 1)
  have hg := Real.log_div_self_rpow_antitoneOn (a := -x) (by linarith)
    (hle k) (hle l) (by exact_mod_cast (by omega : N + k + 1 ≤ N + l + 1))
  simp only [b]
  rw [term_eq x _ (by omega), term_eq x _ (by omega)]
  have := Real.exp_le_exp.mpr hg
  unfold g
  linarith

theorem alt_tendsto (x : ℝ) (hx : x < 0) :
    ∃ S, Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * b x i) atTop (𝓝 S) := by
  set N := ⌈Real.exp (-x)⁻¹⌉₊
  have h0 : Tendsto (fun k : ℕ => b x (N + k)) atTop (𝓝 0) :=
    (b_tendsto x hx).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k N) tendsto_id)
  obtain ⟨l, hl⟩ := (b_antitone x hx).tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨(∑ i ∈ range N, (-1 : ℝ) ^ i * b x i) + (-1) ^ N * l, ?_⟩
  rw [← tendsto_add_atTop_iff_nat N]
  have : (fun k => ∑ i ∈ range (k + N), (-1 : ℝ) ^ i * b x i) =
      fun k => (∑ i ∈ range N, (-1 : ℝ) ^ i * b x i) +
        (-1) ^ N * ∑ i ∈ range k, (-1 : ℝ) ^ i * b x (N + i) := by
    funext k
    rw [add_comm k N, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  rw [this]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hl)

theorem summable_b (x : ℝ) (hx : x < 0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (-1 : ℝ) ^ n * b x n * r ^ n := by
  obtain ⟨C, hC⟩ := b_bdd x hx
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hr0 n)

theorem summable_geo (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (-r) ^ n :=
  summable_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1)

theorem term_split (x r : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * term x (n + 1) * r ^ (n + 1) =
      -(r * ((-1 : ℝ) ^ n * b x n * r ^ n + (-r) ^ n)) := by
  rw [neg_pow r n]
  simp only [b]
  ring

theorem summable_main (x : ℝ) (hx : x < 0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (-1 : ℝ) ^ (n + 1) * term x (n + 1) * r ^ (n + 1) := by
  simp_rw [term_split]
  exact (((summable_b x hx r hr0 hr1).add (summable_geo r hr0 hr1)).mul_left r).neg

theorem abelSum_eq (x : ℝ) (hx : x < 0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abelSum x r = r * ((∑' n : ℕ, (-1 : ℝ) ^ n * b x n * r ^ n) + (1 - -r)⁻¹) := by
  unfold abelSum
  simp_rw [term_split]
  rw [tsum_neg, neg_neg, tsum_mul_left,
    (summable_b x hx r hr0 hr1).tsum_add (summable_geo r hr0 hr1),
    tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1)]

end OMA.P436662

open OMA.P436662 in
theorem OMA.solution : type_of% @OMA.S_mo_436662.main := by
  intro x hx
  refine ⟨term_tendsto x hx, fun r hr0 hr1 => summable_main x hx r hr0 hr1, ?_⟩
  obtain ⟨S, hS⟩ := alt_tendsto x hx
  have hA := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hS
  refine ⟨1 * (S + (1 - -1)⁻¹), ?_⟩
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 1)
  have hgeo : Tendsto (fun r : ℝ => (1 - -r)⁻¹) (𝓝[<] 1) (𝓝 (1 - -1)⁻¹) :=
    ((tendsto_const_nhds.sub hid.neg)).inv₀ (by norm_num)
  have hlim := hid.mul (hA.add hgeo)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (abelSum_eq x hx r hr.1.le hr.2).symm
