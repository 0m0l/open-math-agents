import OMAStatements.S_mo_203107

open MeasureTheory Filter Set OMA.S_mo_203107
open scoped ENNReal Topology

section

variable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
variable {ℱ : Filtration unitInterval m}
variable {X Y : unitInterval → Ω → ℝ}

lemma mo203107_pt_mono (N : ℕ) : Monotone (pt N) := by
  intro i j hij
  exact Set.monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N))

lemma mo203107_pt_val {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    (pt N k : ℝ) = (k : ℝ) / N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_one hp).2 (by exact_mod_cast hk)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

lemma mo203107_pt_zero (N : ℕ) : pt N 0 = 0 := by
  apply Subtype.ext
  simp [pt]

lemma mo203107_pt_last {N : ℕ} (hN : 0 < N) : pt N N = 1 := by
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  apply Subtype.ext
  simp [mo203107_pt_val le_rfl hN, hne]

noncomputable def mo203107_inc (X : unitInterval → Ω → ℝ) (N k : ℕ) : Ω → ℝ :=
  X (pt N (k + 1)) - X (pt N k)

noncomputable def mo203107_error (μ : Measure Ω) (ℱ : Filtration unitInterval m)
    (X : unitInterval → Ω → ℝ) (N n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n,
    (μ[mo203107_inc X N k | ℱ (pt N k)] - mo203107_inc X N k)

lemma mo203107_error_succ (N n : ℕ) :
    mo203107_error μ ℱ X N (n + 1) =
      mo203107_error μ ℱ X N n +
        (μ[mo203107_inc X N n | ℱ (pt N n)] - mo203107_inc X N n) := by
  simp only [mo203107_error, Finset.sum_range_succ]

lemma mo203107_inc_nonneg (hX : ∀ ω, Monotone fun t => X t ω)
    (N k : ℕ) (ω : Ω) : 0 ≤ mo203107_inc X N k ω :=
  sub_nonneg.mpr (hX ω (mo203107_pt_mono N (Nat.le_succ k)))

lemma mo203107_inc_sum (X : unitInterval → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range n, mo203107_inc X N k ω = X (pt N n) ω - X (pt N 0) ω :=
  Finset.sum_range_sub (fun k => X (pt N k) ω) n

lemma mo203107_error_integrable (hX : ∀ t, Integrable (X t) μ) (N n : ℕ) :
    Integrable (mo203107_error μ ℱ X N n) μ := by
  induction n with
  | zero => simp [mo203107_error]
  | succ n ih =>
    rw [mo203107_error_succ]
    exact ih.add (integrable_condExp.sub ((hX _).sub (hX _)))

lemma mo203107_error_adapted (hX : StronglyAdapted ℱ X) (N n : ℕ) :
    @StronglyMeasurable Ω ℝ _ (ℱ (pt N n)) (mo203107_error μ ℱ X N n) := by
  induction n with
  | zero => simp [mo203107_error, Pi.zero_def, stronglyMeasurable_const]
  | succ n ih =>
    rw [mo203107_error_succ]
    have hle := ℱ.mono (mo203107_pt_mono N (Nat.le_succ n))
    exact (ih.mono hle).add ((stronglyMeasurable_condExp.mono hle).sub
      ((hX _).sub ((hX _).mono hle)))

lemma mo203107_error_memLp (hX : ∀ t, MemLp (X t) 2 μ) (N n : ℕ) :
    MemLp (mo203107_error μ ℱ X N n) 2 μ := by
  induction n with
  | zero => simp [mo203107_error]
  | succ n ih =>
    rw [mo203107_error_succ]
    have hd : MemLp (mo203107_inc X N n) 2 μ := (hX _).sub (hX _)
    exact ih.add ((hd.condExp (by norm_num)).sub hd)

lemma mo203107_martingale_diff_zero [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) {s t : unitInterval} (hst : s ≤ t) :
    μ[X t - X s | ℱ s] =ᵐ[μ] 0 := by
  have := isFiniteMeasure_trim (μ := μ) (ℱ.le s)
  have he := condExp_sub (hX.integrable t) (hX.integrable s) (ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyAdapted s) (hX.integrable s)] at he
  filter_upwards [he, hX.condExp_ae_eq hst] with ω ha hb
  simpa [Pi.sub_apply, hb] using ha

-- The martingale identities for X and X squared minus Y identify the conditional increments.
lemma mo203107_cond_sq [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : ∀ t, MemLp (X t) 2 μ)
    (hY : ∀ t, Integrable (Y t) μ)
    (hXY : Martingale (fun t ω => X t ω ^ 2 - Y t ω) ℱ μ)
    {s t : unitInterval} (hst : s ≤ t) :
    μ[(fun ω => (X t ω - X s ω) ^ 2) | ℱ s] =ᵐ[μ]
      μ[Y t - Y s | ℱ s] := by
  let d := X t - X s
  let q := fun ω => 2 * X s ω
  let b := (fun ω => X t ω ^ 2 - Y t ω) - (fun ω => X s ω ^ 2 - Y s ω)
  let a := fun ω => (X t ω - X s ω) ^ 2
  have hd : MemLp d 2 μ := (hp t).sub (hp s)
  have hqd : Integrable (q * d) μ := ((hp s).const_mul 2).integrable_mul hd
  have hb : Integrable b μ := (hXY.integrable t).sub (hXY.integrable s)
  have ha : Integrable a μ := hd.integrable_sq
  have hsplit : a - (Y t - Y s) = b - q * d := by
    funext ω
    simp only [a, b, q, d, Pi.sub_apply, Pi.mul_apply]
    ring
  have hleft := condExp_sub ha ((hY t).sub (hY s)) (ℱ s)
  rw [hsplit] at hleft
  have hright := condExp_sub hb hqd (ℱ s)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((hX.stronglyAdapted s).const_mul 2) hqd (hd.integrable (by norm_num))
  filter_upwards [hleft, hright, hpull, mo203107_martingale_diff_zero hX hst,
    mo203107_martingale_diff_zero hXY hst] with ω hl hr hq h0 h1
  change μ[a | ℱ s] ω = μ[Y t - Y s | ℱ s] ω
  change μ[d | ℱ s] ω = 0 at h0
  change μ[b | ℱ s] ω = 0 at h1
  change μ[q * d | ℱ s] ω = q ω * μ[d | ℱ s] ω at hq
  rw [h0, mul_zero] at hq
  rw [hr] at hl
  simp only [Pi.sub_apply, h1, hq, sub_self] at hl
  exact sub_eq_zero.mp hl.symm

-- At each step the old error and the conditional increment are measurable at the left endpoint.
lemma mo203107_variance [IsFiniteMeasure μ] (hX : StronglyAdapted ℱ X)
    (hp : ∀ t, MemLp (X t) 2 μ) (N n : ℕ) :
    (∫ ω, mo203107_error μ ℱ X N n ω ^ 2 ∂μ) ≤
      ∑ k ∈ Finset.range n, ∫ ω, mo203107_inc X N k ω ^ 2 ∂μ := by
  induction n with
  | zero => simp [mo203107_error]
  | succ n ih =>
    let d := mo203107_inc X N n
    let c := μ[d | ℱ (pt N n)]
    let e := mo203107_error μ ℱ X N n
    let q := fun ω => 2 * (e ω + c ω)
    have hF := ℱ.le (pt N n)
    have := isFiniteMeasure_trim (μ := μ) hF
    have hd : MemLp d 2 μ := (hp _).sub (hp _)
    have hc : MemLp c 2 μ := hd.condExp (by norm_num)
    have he : MemLp e 2 μ := mo203107_error_memLp hp N n
    have hq : MemLp q 2 μ := (he.add hc).const_mul 2
    have hqm : @StronglyMeasurable Ω ℝ _ (ℱ (pt N n)) q :=
      ((mo203107_error_adapted hX N n).add stronglyMeasurable_condExp).const_mul 2
    have hqd : Integrable (q * d) μ := hq.integrable_mul hd
    have hqc : Integrable (q * c) μ := hq.integrable_mul hc
    have hmul : (∫ ω, q ω * d ω ∂μ) = ∫ ω, q ω * c ω ∂μ :=
      (integral_condExp (f := q * d) hF).symm.trans
        (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
          hqm hqd (hd.integrable (by norm_num))))
    have hcv : 0 ≤ ∫ ω, c ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    rw [mo203107_error_succ, Finset.sum_range_succ]
    change (∫ ω, (e ω + (c ω - d ω)) ^ 2 ∂μ) ≤ _
    calc
      _ = ∫ ω, (e ω ^ 2 + d ω ^ 2 - c ω ^ 2) + (q ω * c ω - q ω * d ω) ∂μ := by
        congr 1
        funext ω
        dsimp only [q]
        ring
      _ = (∫ ω, e ω ^ 2 ∂μ) + (∫ ω, d ω ^ 2 ∂μ) - (∫ ω, c ω ^ 2 ∂μ) := by
        have h₁ := integral_add ((he.integrable_sq.add hd.integrable_sq).sub hc.integrable_sq)
          (hqc.sub hqd)
        have h₂ := integral_sub (he.integrable_sq.add hd.integrable_sq) hc.integrable_sq
        have h₃ := integral_add he.integrable_sq hd.integrable_sq
        have h₄ := integral_sub hqc hqd
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h₁ h₂ h₃ h₄
        rw [h₁, h₂, h₃, h₄, hmul, sub_self, add_zero]
      _ ≤ _ := by
        change (∫ ω, e ω ^ 2 ∂μ) + (∫ ω, d ω ^ 2 ∂μ) - (∫ ω, c ω ^ 2 ∂μ) ≤
          (∑ k ∈ Finset.range n, ∫ ω, mo203107_inc X N k ω ^ 2 ∂μ) +
            (∫ ω, d ω ^ 2 ∂μ)
        exact (sub_le_self _ hcv).trans (add_le_add ih le_rfl)

lemma mo203107_pt_dist {N k : ℕ} (hk : k < N) :
    dist (pt N (k + 1)) (pt N k) = (1 : ℝ) / N := by
  have hN : 0 < N := by omega
  change dist (pt N (k + 1) : ℝ) (pt N k : ℝ) = _
  rw [Real.dist_eq, mo203107_pt_val (Nat.succ_le_of_lt hk) hN,
    mo203107_pt_val hk.le hN, Nat.cast_succ, ← sub_div]
  rw [show (k : ℝ) + 1 - k = 1 by ring, abs_of_nonneg (by positivity)]

-- Uniform continuity makes the largest increment small, and monotonicity bounds their sum.
lemma mo203107_squares_tendsto [IsFiniteMeasure μ] (hX : StronglyAdapted ℱ X)
    (hcont : ∀ ω, Continuous fun t => X t ω)
    (hmono : ∀ ω, Monotone fun t => X t ω)
    {K : ℝ} (hK : 0 ≤ K) (hlo : ∀ t ω, 0 ≤ X t ω) (hhi : ∀ t ω, X t ω ≤ K) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, ∫ ω, mo203107_inc X N k ω ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hp (t) : MemLp (X t) 2 μ :=
    MemLp.of_bound ((hX t).mono (ℱ.le t)).aestronglyMeasurable K
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hlo t ω)] using hhi t ω)
  have hi (N k) : Integrable (fun ω => mo203107_inc X N k ω ^ 2) μ := by
    exact (show MemLp (mo203107_inc X N k) 2 μ from (hp _).sub (hp _)).integrable_sq
  let f := fun N ω => ∑ k ∈ Finset.range N, mo203107_inc X N k ω ^ 2
  have hsum (N ω) : ∑ k ∈ Finset.range N, mo203107_inc X N k ω ≤ K := by
    rw [mo203107_inc_sum]
    exact (sub_le_self _ (hlo _ _)).trans (hhi _ _)
  have hnon (N ω) : 0 ≤ f N ω := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hmul (N ω) {b : ℝ} (hb : 0 ≤ b)
      (hs : ∀ k ∈ Finset.range N, mo203107_inc X N k ω ≤ b) :
      f N ω ≤ b * K := by
    calc
      f N ω ≤ ∑ k ∈ Finset.range N, b * mo203107_inc X N k ω :=
        Finset.sum_le_sum fun k hk => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hs k hk) (mo203107_inc_nonneg hmono N k ω)
      _ ≤ b * K := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum N ω) hb
  have hf : Tendsto (fun N => ∫ ω, f N ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Ω) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => K ^ 2)
    · exact fun N => (integrable_finsetSum _ fun k _ => hi N k).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon N ω), pow_two]
      exact hmul N ω hK fun k _ =>
        (sub_le_self _ (hlo _ _)).trans (hhi _ _)
    · refine ae_of_all _ fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
      have hb : 0 < ε / (K + 1) := div_pos hε (by linarith)
      have hu := CompactSpace.uniformContinuous_of_continuous (hcont ω)
      obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu _ hb
      have ht : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [(tendsto_order.1 ht).2 δ hδ] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnon N ω)]
      refine (hmul N ω hb.le fun k hk => ?_).trans_lt ?_
      · have hc := hclose (show dist (pt N (k + 1)) (pt N k) < δ by
          rw [mo203107_pt_dist (Finset.mem_range.mp hk)]
          exact hN)
        rw [Real.dist_eq] at hc
        change |mo203107_inc X N k ω| < _ at hc
        rw [abs_of_nonneg (mo203107_inc_nonneg hmono N k ω)] at hc
        exact hc.le
      · calc
          ε / (K + 1) * K < ε / (K + 1) * (K + 1) := by gcongr; linarith
          _ = ε := div_mul_cancel₀ _ (by linarith)
  simpa only [f, integral_finsetSum _ (fun k _ => hi _ k)] using hf

lemma mo203107_bounded_tendsto [IsProbabilityMeasure μ] (hX : StronglyAdapted ℱ X)
    (hcont : ∀ ω, Continuous fun t => X t ω)
    (hmono : ∀ ω, Monotone fun t => X t ω)
    {K : ℝ} (hK : 0 ≤ K) (hlo : ∀ t ω, 0 ≤ X t ω) (hhi : ∀ t ω, X t ω ≤ K) :
    Tendsto (fun N => ∫ ω, |mo203107_error μ ℱ X N N ω| ∂μ) atTop (𝓝 0) := by
  have hp (t) : MemLp (X t) 2 μ :=
    MemLp.of_bound ((hX t).mono (ℱ.le t)).aestronglyMeasurable K
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hlo t ω)] using hhi t ω)
  have hz := mo203107_squares_tendsto (μ := μ) hX hcont hmono hK hlo hhi
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [(tendsto_order.1 hz).2 (δ ^ 2) (sq_pos_of_pos hδ)] with N hN
  let e := mo203107_error μ ℱ X N N
  have he := mo203107_error_memLp hp N N (ℱ := ℱ)
  have hsq : (∫ ω, e ω ^ 2 ∂μ) < δ ^ 2 :=
    (mo203107_variance hX hp N N).trans_lt hN
  have hle : (∫ ω, δ * |e ω| ∂μ) ≤ ∫ ω, δ ^ 2 + e ω ^ 2 ∂μ := by
    refine integral_mono_ae ((he.integrable (by norm_num)).abs.const_mul δ)
      ((integrable_const (δ ^ 2)).add he.integrable_sq) (ae_of_all _ fun ω => ?_)
    change δ * |e ω| ≤ δ ^ 2 + e ω ^ 2
    nlinarith [sq_nonneg (|e ω| - δ), sq_abs (e ω), mul_nonneg hδ.le (abs_nonneg (e ω))]
  rw [integral_const_mul, integral_add (integrable_const (δ ^ 2)) he.integrable_sq] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have hi : 0 ≤ ∫ ω, |e ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hi]
  by_contra! hbad
  have hc := mul_le_mul_of_nonneg_left hbad hδ.le
  change δ * ε ≤ δ * (∫ ω, |e ω| ∂μ) at hc
  have heps : ε = 2 * δ := by dsimp [δ]; ring
  rw [heps] at hc
  nlinarith

lemma mo203107_tail_bound [IsFiniteMeasure μ] (hX : ∀ t, Integrable (X t) μ)
    (hmono : ∀ ω, Monotone fun t => X t ω) (hlo : ∀ t ω, 0 ≤ X t ω) (N : ℕ) :
    (∫ ω, |mo203107_error μ ℱ X N N ω| ∂μ) ≤ 2 * ∫ ω, X 1 ω ∂μ := by
  let d := mo203107_inc X N
  let c := fun k => μ[d k | ℱ (pt N k)]
  have hd (k) : Integrable (d k) μ := (hX _).sub (hX _)
  have hc (k) : Integrable (c k) μ := integrable_condExp
  have hpos : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ c k ω := ae_all_iff.2 fun k =>
    condExp_nonneg (ae_of_all _ (mo203107_inc_nonneg hmono N k))
  calc
    _ ≤ ∫ ω, ∑ k ∈ Finset.range N, (c k ω + d k ω) ∂μ := by
      refine integral_mono_ae (mo203107_error_integrable hX N N).abs
        (integrable_finsetSum _ fun k _ => (hc k).add (hd k)) ?_
      filter_upwards [hpos] with ω hω
      change |mo203107_error μ ℱ X N N ω| ≤ _
      simp only [mo203107_error, Finset.sum_apply, Pi.sub_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      change |c k ω - d k ω| ≤ c k ω + d k ω
      have hdn : 0 ≤ d k ω := mo203107_inc_nonneg hmono N k ω
      rw [sub_eq_add_neg]
      simpa only [abs_neg, abs_of_nonneg (hω k), abs_of_nonneg hdn] using
        abs_add_le (c k ω) (-d k ω)
    _ = ∑ k ∈ Finset.range N, 2 * ∫ ω, d k ω ∂μ := by
      have hsum := integral_finsetSum (Finset.range N) (fun k _ => (hc k).add (hd k))
      simp only [Pi.add_apply] at hsum
      rw [hsum]
      apply Finset.sum_congr rfl
      intro k _
      have hF := ℱ.le (pt N k)
      have := isFiniteMeasure_trim (μ := μ) hF
      have hcd := integral_add (hc k) (hd k)
      rw [hcd]
      change (∫ ω, μ[d k | ℱ (pt N k)] ω ∂μ) + _ = _
      rw [integral_condExp hF, two_mul]
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => hd k)]
      refine mul_le_mul_of_nonneg_left (integral_mono_ae
        (integrable_finsetSum _ fun k _ => hd k) (hX 1) (ae_of_all _ fun ω => ?_)) (by norm_num)
      change ∑ k ∈ Finset.range N, mo203107_inc X N k ω ≤ X 1 ω
      rw [mo203107_inc_sum]
      exact (sub_le_self _ (hlo _ _)).trans (hmono ω (show pt N N ≤ 1 from unitInterval.le_one _))

lemma mo203107_error_add {Z : unitInterval → Ω → ℝ}
    (hY : ∀ t, Integrable (Y t) μ) (hZ : ∀ t, Integrable (Z t) μ)
    (hadd : ∀ t, X t = Y t + Z t) (N : ℕ) :
    mo203107_error μ ℱ X N N =ᵐ[μ] mo203107_error μ ℱ Y N N + mo203107_error μ ℱ Z N N := by
  have hinc (k) : mo203107_inc X N k = mo203107_inc Y N k + mo203107_inc Z N k := by
    funext ω
    simp only [mo203107_inc, hadd, Pi.add_apply, Pi.sub_apply]
    ring
  have hce (k) : μ[mo203107_inc X N k | ℱ (pt N k)] =ᵐ[μ]
      μ[mo203107_inc Y N k | ℱ (pt N k)] + μ[mo203107_inc Z N k | ℱ (pt N k)] := by
    rw [hinc]
    exact condExp_add ((hY _).sub (hY _)) ((hZ _).sub (hZ _)) _
  filter_upwards [ae_all_iff.2 hce] with ω hω
  simp only [mo203107_error, Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hω k, hinc]
  simp only [Pi.add_apply]
  ring

lemma mo203107_error_tendsto [IsProbabilityMeasure μ] (hX : StronglyAdapted ℱ X)
    (hI : ∀ t, Integrable (X t) μ) (hcont : ∀ ω, Continuous fun t => X t ω)
    (hmono : ∀ ω, Monotone fun t => X t ω) (hlo : ∀ t ω, 0 ≤ X t ω) :
    Tendsto (fun N => ∫ ω, |mo203107_error μ ℱ X N N ω| ∂μ) atTop (𝓝 0) := by
  -- The clipped process has a square-integrable error, and the excess has a uniform L1 bound.
  let B (K : ℕ) t ω := min (X t ω) (K : ℝ)
  let C (K : ℕ) t ω := X t ω - B K t ω
  have hB (K) : StronglyAdapted ℱ (B K) := fun t =>
    ((hX t).measurable.min measurable_const).stronglyMeasurable
  have hB0 (K t ω) : 0 ≤ B K t ω := le_min (hlo t ω) (Nat.cast_nonneg K)
  have hBK (K t ω) : B K t ω ≤ K := min_le_right _ _
  have hBi (K t) : Integrable (B K t) μ :=
    (integrable_const (K : ℝ)).mono' ((hB K t).mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hB0 K t ω)] using hBK K t ω)
  have hCi (K t) : Integrable (C K t) μ := (hI t).sub (hBi K t)
  have hCeq (K t ω) : C K t ω = max (X t ω - (K : ℝ)) 0 := by
    change X t ω - min (X t ω) (K : ℝ) = _
    rcases le_total (X t ω) (K : ℝ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hC0 (K t ω) : 0 ≤ C K t ω := by rw [hCeq]; exact le_max_right _ _
  have hCm (K ω) : Monotone fun t => C K t ω := by
    intro s t hst
    simp only [hCeq]
    exact max_le_max (sub_le_sub_right (hmono ω hst) _) le_rfl
  have htail : Tendsto (fun K => ∫ ω, C K 1 ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Ω) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (X 1)
    · exact fun K => (hCi K 1).aestronglyMeasurable
    · exact hI 1
    · intro K
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hC0 K 1 ω)]
      exact sub_le_self _ (hB0 K 1 ω)
    · refine ae_of_all _ fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨K, hK⟩ := exists_nat_gt (X 1 ω)
      filter_upwards [eventually_ge_atTop K] with n hn
      have hxn : X 1 ω ≤ (n : ℝ) := hK.le.trans (by exact_mod_cast hn)
      simpa [C, B, min_eq_left hxn] using hε
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨K, hK⟩ := ((tendsto_order.1 htail).2 (ε / 4) (by positivity)).exists
  have hbounded := mo203107_bounded_tendsto (μ := μ) (hB K)
    (fun ω => (hcont ω).min continuous_const)
    (fun ω s t hst => min_le_min (hmono ω hst) le_rfl)
    (Nat.cast_nonneg K) (hB0 K) (hBK K)
  filter_upwards [(tendsto_order.1 hbounded).2 (ε / 2) (by positivity)] with N hN
  have hsplit : X = fun t => B K t + C K t := by
    funext t ω
    simp only [C, Pi.add_apply]
    ring
  have hsplit_ae := mo203107_error_add (ℱ := ℱ) (hBi K) (hCi K)
    (fun t => congrFun hsplit t) N
  have hA := (mo203107_error_integrable (ℱ := ℱ) hI N N).abs
  have hBI := (mo203107_error_integrable (ℱ := ℱ) (hBi K) N N).abs
  have hCI := (mo203107_error_integrable (ℱ := ℱ) (hCi K) N N).abs
  have hupper : (∫ ω, |mo203107_error μ ℱ X N N ω| ∂μ) ≤
      (∫ ω, |mo203107_error μ ℱ (B K) N N ω| ∂μ) +
        (∫ ω, |mo203107_error μ ℱ (C K) N N ω| ∂μ) := by
    rw [← integral_add hBI hCI]
    refine integral_mono_ae hA (hBI.add hCI) ?_
    filter_upwards [hsplit_ae] with ω hω
    change |mo203107_error μ ℱ X N N ω| ≤ _
    rw [hω, Pi.add_apply]
    exact abs_add_le _ _
  have hcrest := mo203107_tail_bound (ℱ := ℱ) (hCi K) (hCm K) (hC0 K) N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  linarith

end

theorem OMA.solution : type_of% @OMA.S_mo_203107.main := by
  intro Ω m μ hμ ℱ M hM _ hM₂ A hA hAc hAm hAz hMA
  have hLp (t : unitInterval) : MemLp (M t) 2 μ :=
    (hM₂.condExp (by norm_num)).ae_eq
      (hM.condExp_ae_eq (show t ≤ 1 from t.property.2))
  have hAi (t) : Integrable (A t) μ := by
    refine ((hLp t).integrable_sq.sub (hMA.integrable t)).congr (ae_of_all _ fun ω => ?_)
    change M t ω ^ 2 - (M t ω ^ 2 - A t ω) = A t ω
    ring
  have hAn (t : unitInterval) (ω : Ω) : 0 ≤ A t ω := by
    have h := hAm ω (show (0 : unitInterval) ≤ t from t.property.1)
    simpa only [hAz ω] using h
  have hlim := mo203107_error_tendsto hA.stronglyAdapted hAi hAc hAm hAn
  have hcompare (N : ℕ) (hN : 0 < N) :
      predVarDisc μ ℱ M N - A 1 =ᵐ[μ] mo203107_error μ ℱ A N N := by
    have hcond (k : ℕ) := mo203107_cond_sq hM hLp hAi hMA
      (mo203107_pt_mono N (Nat.le_succ k))
    filter_upwards [ae_all_iff.2 hcond] with ω hω
    simp only [predVarDisc, mo203107_error, Finset.sum_apply, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, mo203107_inc_sum, mo203107_pt_last hN,
      mo203107_pt_zero, hAz, sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact hω k
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num)
  · intro N
    rw [predVarDisc]
    have hi : Integrable
        (fun ω => ∑ k ∈ Finset.range N, μ[(fun ω => (M (pt N (k + 1)) ω - M (pt N k) ω) ^ 2) |
          ℱ (pt N k)] ω) μ :=
      integrable_finsetSum _ fun _ _ => integrable_condExp
    convert hi.aestronglyMeasurable using 1
    funext ω
    simp only [Finset.sum_apply]
  · exact (hAi 1).aestronglyMeasurable
  · have hh := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [eLpNorm_congr_ae (hcompare N hN), eLpNorm_one_eq_lintegral_enorm,
      ofReal_integral_eq_lintegral_ofReal (mo203107_error_integrable (ℱ := ℱ) hAi N N).abs
        (ae_of_all _ fun ω => abs_nonneg _)]
    simp only [Real.enorm_eq_ofReal_abs]
