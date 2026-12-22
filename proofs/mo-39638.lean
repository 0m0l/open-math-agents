import OMAStatements.S_mo_39638

/-!
# A continuous-time Kingman decomposition

To construct the additive minorant, average differences with a common terminal
time. If `m` is the expected increment and `B_L(t)` is the defect averaged
over terminal offsets in `[0,L]`, its mean is `m(t)` plus the difference
between the integrals of `m` on `[0,t]` and `[L,L+t]`, divided by `L`.
This converges to `m(t) - c*t` uniformly for bounded `t`.

The defects are nonnegative. On the unit time window, transport a small set
along the semiflow and compare the sum of `M` short defects with a single
long defect at `M*t`. For large `M` and then sufficiently large `L`, the
long defect's expected mass divided by `M` is small. This gives uniform
integrability on the window.

Convex averages found by Hilbert-space truncation converge in L¹ on that window.
Integrating the approximate cocycle identity over a half-unit interval recovers
a jointly measurable version at each fixed short time. Subdivision extends it to
all times. The inequalities and the time constant then pass to the L¹ limit.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

noncomputable section

namespace KingmanContinuous

private abbrev Tail (n : ℕ) := {i : ℕ // n ≤ i}

private structure Weights (n : ℕ) where
  terms : Finset (Tail n)
  weight : Tail n → ℝ
  nonneg : ∀ i ∈ terms, 0 ≤ weight i
  total : ∑ i ∈ terms, weight i = 1

private def Weights.avg {E : Type*} [AddCommMonoid E] [SMul ℝ E] {n : ℕ}
    (w : Weights n) (f : ℕ → E) : E :=
  ∑ i ∈ w.terms, w.weight i • f i.val

private lemma norm_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (w : Weights n) (f : ℕ → E) (C : ℝ)
    (h : ∀ i, n ≤ i → ‖f i‖ ≤ C) : ‖w.avg f‖ ≤ C := by
  unfold Weights.avg
  calc
    _ ≤ ∑ i ∈ w.terms, ‖w.weight i • f i.val‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ w.terms, w.weight i * C := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (w.nonneg i hi)]
      exact mul_le_mul_of_nonneg_left (h i.val i.property) (w.nonneg i hi)
    _ = C := by rw [← Finset.sum_mul, w.total, one_mul]

/-- The squared distance between two approximate minimizers is controlled by the gap of
their squared norms above the infimum on the earlier convex hull. -/
private lemma cauchy_tail_averages {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (M : ℝ) (hb : ∀ i, ‖f i‖ ≤ M) :
    ∃ w : ∀ n, Weights n, CauchySeq (fun n => (w n).avg f) := by
  classical
  let K (n : ℕ) := convexHull ℝ (Set.range (fun i : Tail n => f i.val))
  have hk (n : ℕ) : (K n).Nonempty := ⟨f n, subset_convexHull ℝ _ ⟨⟨n, le_rfl⟩, rfl⟩⟩
  have hnest : Antitone K := by
    intro n m hnm
    apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, hnm.trans i.property⟩, rfl⟩
  let d (n : ℕ) := sInf ((fun x : E => ‖x‖ ^ 2) '' K n)
  have hds (n : ℕ) : BddBelow ((fun x : E => ‖x‖ ^ 2) '' K n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    positivity
  have hdle {n : ℕ} {x : E} (hx : x ∈ K n) : d n ≤ ‖x‖ ^ 2 :=
    csInf_le (hds n) ⟨x, hx, rfl⟩
  have hmono : Monotone d := by
    intro n m hnm
    exact le_csInf ((hk m).image _) fun z ⟨x, hx, hz⟩ => hz ▸ hdle (hnest hnm hx)
  have hbd : BddAbove (Set.range d) := by
    use M ^ 2
    rintro _ ⟨n, rfl⟩
    have hfn : f n ∈ K n := subset_convexHull ℝ _ ⟨⟨n, le_rfl⟩, rfl⟩
    exact (hdle hfn).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2)
  have hlim : Tendsto d atTop (𝓝 (⨆ n, d n)) := tendsto_atTop_ciSup hmono hbd
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
  have hnear (n : ℕ) : ∃ x ∈ K n, ‖x‖ ^ 2 < d n + δ n := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := exists_lt_of_csInf_lt ((hk n).image _) (lt_add_of_pos_right _ (hδ n))
    exact ⟨x, hx, hz⟩
  choose x hx hnear using hnear
  have hw (n : ℕ) : ∃ w : Weights n, w.avg f = x n := by
    have hx' := hx n
    dsimp [K] at hx'
    rw [convexHull_range_eq_exists_affineCombination] at hx'
    obtain ⟨s, v, hv₀, hv₁, hv⟩ := hx'
    exact ⟨⟨s, v, hv₀, hv₁⟩, by
      simpa [Weights.avg, Finset.affineCombination_eq_linear_combination _ _ _ hv₁] using hv⟩
  choose weights hw using hw
  refine ⟨weights, ?_⟩
  simp_rw [hw]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsumlim : Tendsto (fun n => d n + δ n) atTop (𝓝 (⨆ n, d n)) := by
    simpa using hlim.add hδlim
  have hhi : ∀ᶠ n in atTop, d n + δ n < (⨆ k, d k) + ε ^ 2 / 8 :=
    hsumlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < ε ^ 2 / 8)))
  have hlo : ∀ᶠ n in atTop, (⨆ k, d k) - ε ^ 2 / 8 < d n :=
    hlim.eventually (lt_mem_nhds (by linarith [sq_pos_of_pos hε]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hhi.and hlo)
  refine ⟨N, ?_⟩
  have hordered (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) (hnm : n ≤ m) :
      dist (x n) (x m) < ε := by
    have hmid : (1 / 2 : ℝ) • (x n + x m) ∈ K n := by
      have h := (convex_convexHull ℝ (Set.range fun i : Tail n => f i.val)) (hx n) (hnest hnm (hx m))
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      simpa only [smul_add] using h
    have hp := parallelogram_law_with_norm_mul ℝ (x n) (x m)
    have hbmid := hdle hmid
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hbmid
    have h₁ := (hnear n).trans (hN n hn).1
    have h₂ := (hnear m).trans (hN m hm).1
    have h₃ := (hN n hn).2
    rw [dist_eq_norm]
    by_contra! he
    have hsq := pow_le_pow_left₀ hε.le he 2
    have := sq_pos_of_pos hε
    nlinarith
  intro n hn m hm
  rcases le_total n m with h | h
  · exact hordered n m hn hm h
  · rw [dist_comm]
    exact hordered m n hm hn h


section Compactness

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

private def l1Norm (μ : Measure A) (g : A → ℝ) : ℝ := ∫ a, |g a| ∂μ

private lemma l1Norm_nonneg (μ : Measure A) (g : A → ℝ) : 0 ≤ l1Norm μ g :=
  integral_nonneg fun _ => abs_nonneg _

private lemma l1Norm_congr {f g : A → ℝ} (h : f =ᵐ[μ] g) : l1Norm μ f = l1Norm μ g :=
  integral_congr_ae (h.fun_comp abs)

private lemma l1Norm_sub_triangle {f g h : A → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    l1Norm μ (f - h) ≤ l1Norm μ (f - g) + l1Norm μ (g - h) := by
  unfold l1Norm
  rw [← integral_add (hf.sub hg).abs (hg.sub hh).abs]
  apply integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
  intro a
  exact abs_sub_le (f a) (g a) (h a)

private lemma l1Norm_sub_symm (μ : Measure A) (f g : A → ℝ) :
    l1Norm μ (f - g) = l1Norm μ (g - f) :=
  integral_congr_ae (ae_of_all _ fun a => abs_sub_comm (f a) (g a))

private lemma l1Norm_lp_one {f : A → ℝ} (hf : MemLp f 1 μ) :
    l1Norm μ f = ‖hf.toLp f‖ := by
  rw [l1Norm, Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm]
  exact integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable

private lemma l1Norm_le_lp_two [IsProbabilityMeasure μ] {f : A → ℝ} (hf : MemLp f 2 μ) :
    l1Norm μ f ≤ ‖hf.toLp f‖ := by
  have hf₁ := hf.mono_exponent (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  rw [l1Norm_lp_one hf₁, Lp.norm_toLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
  simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hf.aestronglyMeasurable

private lemma lp_two_bound [IsProbabilityMeasure μ] {f : A → ℝ} (C : ℝ)
    (hc : 0 ≤ C) (hf : MemLp f 2 μ) (h : ∀ᵐ a ∂μ, |f a| ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  have hb : eLpNorm f 2 μ ≤ eLpNorm (fun _ : A => C) 2 μ := by
    apply eLpNorm_mono_ae
    simpa [Real.norm_eq_abs, abs_of_nonneg hc] using h
  have hcLp : MemLp (fun _ : A => C) 2 μ := memLp_const C
  simpa [eLpNorm_const C (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (show μ ≠ 0 from MeasureTheory.IsProbabilityMeasure.ne_zero μ), measure_univ, abs_of_nonneg hc] using
      ENNReal.toReal_mono hcLp.eLpNorm_lt_top.ne hb

private lemma avg_memLp {n : ℕ} (w : Weights n) {p : ℝ≥0∞} {f : ℕ → A → ℝ}
    (hf : ∀ i, MemLp (f i) p μ) : MemLp (w.avg f) p μ := by
  simpa only [Weights.avg, Finset.sum_apply] using
    memLp_finsetSum' w.terms fun i _ => (hf i.val).const_smul (w.weight i)

private lemma toLp_avg {n : ℕ} (w : Weights n) {p : ℝ≥0∞} {f : ℕ → A → ℝ}
    (hf : ∀ i, MemLp (f i) p μ) :
    (avg_memLp w hf).toLp (w.avg f) = w.avg (fun i => (hf i).toLp (f i)) := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  symm
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  change (fun a => ∑ i ∈ w.terms, (↑↑(w.weight i • (hf i.val).toLp (f i.val)) : A → ℝ) a)
      =ᵐ[μ] fun a => (w.avg f) a
  have he (i : Tail n) :
      (⇑(w.weight i • (hf i.val).toLp (f i.val))) =ᵐ[μ] (w.weight i • f i.val) :=
    (Lp.coeFn_smul _ _).trans (by
      filter_upwards [MemLp.coeFn_toLp (hf i.val)] with a ha
      simp only [Pi.smul_apply, ha])
  filter_upwards [ae_all_iff.2 he] with a ha
  simp only [Weights.avg, Finset.sum_apply, ha]

private lemma l1Norm_avg_le {n : ℕ} (w : Weights n) (g : ℕ → A → ℝ)
    (hg : ∀ i, Integrable (g i) μ) (C : ℝ)
    (h : ∀ i, n ≤ i → l1Norm μ (g i) ≤ C) : l1Norm μ (w.avg g) ≤ C := by
  have hL : ∀ i, MemLp (g i) 1 μ := fun i => memLp_one_iff_integrable.2 (hg i)
  rw [l1Norm_lp_one (avg_memLp w hL), toLp_avg w hL]
  exact norm_avg_le w _ C fun i hi => (l1Norm_lp_one (hL i)) ▸ h i hi

/-- Uniform control of the truncation errors turns Cauchy convex averages in the direct
sum of all bounded truncations into Cauchy averages of the original functions in L1. -/
private lemma compact_averages [IsProbabilityMeasure μ]
    (b : ℕ → A → ℝ) (hb : ∀ i, Measurable (b i))
    (hi : ∀ i, Integrable (b i) μ) (hn : ∀ i a, 0 ≤ b i a)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i,
      l1Norm μ (fun a => b i a - min (b i a) ((k : ℝ) + 1)) ≤ ε) :
    ∃ (w : ∀ i, Weights i) (B : A → ℝ), Measurable B ∧ Integrable B μ ∧
      Tendsto (fun n => l1Norm μ ((w n).avg b - B)) atTop (𝓝 0) := by
  classical
  let trunc (k i : ℕ) (a : A) := min (b i a) ((k : ℝ) + 1) / ((k : ℝ) + 1)
  have hm (k i : ℕ) : Measurable (trunc k i) := (hb i |>.min measurable_const).div_const _
  have htr (k i : ℕ) (a : A) : |trunc k i a| ≤ 1 := by
    have hp : 0 < (k : ℝ) + 1 := by positivity
    rw [abs_of_nonneg (div_nonneg (le_min (hn i a) hp.le) hp.le)]
    exact (div_le_iff₀ hp).2 (by simpa using min_le_right (b i a) ((k : ℝ) + 1))
  have htL (k i : ℕ) : MemLp (trunc k i) 2 μ := MemLp.of_bound (hm k i).aestronglyMeasurable 1
    (ae_of_all _ (htr k i))
  let q (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
  have hq (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have hqs : Memℓp q 2 := by
    apply memℓp_gen
    simp_rw [Real.norm_of_nonneg (hq _).le, q, ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ), Real.rpow_natCast]
    simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let pack (i k : ℕ) : Lp ℝ 2 μ := q k • (htL k i).toLp (trunc k i)
  have hpack (i k : ℕ) : ‖pack i k‖ ≤ ‖q k‖ := by
    change ‖q k • (htL k i).toLp (trunc k i)‖ ≤ ‖q k‖
    rw [norm_smul]
    calc
      _ ≤ ‖q k‖ * 1 := mul_le_mul_of_nonneg_left
        (lp_two_bound 1 zero_le_one (htL k i) (ae_of_all _ (htr k i))) (norm_nonneg _)
      _ = _ := mul_one _
  let H (i : ℕ) : lp (fun _ : ℕ => Lp ℝ 2 μ) 2 := ⟨pack i, hqs.mono fun k => (Real.norm_of_nonneg (hq k).le) ▸ hpack i k⟩
  have Hb (i : ℕ) : ‖H i‖ ≤ ‖(⟨q, hqs⟩ : lp (fun _ : ℕ => ℝ) 2)‖ :=
    lp.norm_mono (by norm_num) (hpack i)
  obtain ⟨w, hw⟩ := cauchy_tail_averages H _ Hb
  let f (n : ℕ) : A → ℝ := (w n).avg b
  have hf (n : ℕ) : MemLp (f n) 1 μ := avg_memLp (w n) (fun i => memLp_one_iff_integrable.2 (hi i))
  have hca : CauchySeq (fun n => (hf n).toLp (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := ht (ε / 4) (by positivity)
    let C : ℝ := ((k : ℝ) + 1) / q k
    have hC : 0 < C := div_pos (by positivity) (hq k)
    have hcauchy := Metric.cauchySeq_iff.1 hw (ε / (2 * C)) (by positivity)
    obtain ⟨N, hN⟩ := hcauchy
    refine ⟨N, ?_⟩
    intro n hn' m hm'
    let g (j : ℕ) : A → ℝ := C • (w j).avg (fun i => q k • trunc k i)
    have hg₂ (j : ℕ) : MemLp (g j) 2 μ :=
      (avg_memLp (w j) (fun i => (htL k i).const_smul (q k))).const_smul C
    have hgf (j : ℕ) : Integrable (g j) μ := (hg₂ j).integrable (by norm_num)
    have he (j : ℕ) :
        (hg₂ j).toLp (g j) = C • (((w j).avg H : lp (fun _ : ℕ => Lp ℝ 2 μ) 2) k) := by
      let ev : lp (fun _ : ℕ => Lp ℝ 2 μ) 2 →L[ℝ] Lp ℝ 2 μ := lp.evalCLM ℝ _ 2 k
      change (hg₂ j).toLp (g j) = C • ev ((w j).avg H)
      rw [show (hg₂ j).toLp (g j) = C • (avg_memLp (w j) (fun i => (htL k i).const_smul (q k))).toLp
          ((w j).avg (fun i => q k • trunc k i)) from MemLp.toLp_const_smul ..]
      rw [toLp_avg (w j) (fun i => (htL k i).const_smul (q k))]
      congr 1
      simp only [Weights.avg, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [MemLp.toLp_const_smul (q k) (htL k i.val)]
      rfl
    have hclose (j : ℕ) : l1Norm μ (f j - g j) ≤ ε / 4 := by
      let diff (i : ℕ) (a : A) := b i a - min (b i a) ((k : ℝ) + 1)
      have hid (i : ℕ) (a : A) : C * (q k * trunc k i a) = min (b i a) ((k : ℝ) + 1) := by
        have hp : (k : ℝ) + 1 ≠ 0 := by positivity
        dsimp [C, trunc]
        field_simp [(hq k).ne', hp]
        <;> ring
      have hfg : f j - g j = (w j).avg diff := by
        funext a
        simp only [f, g, Weights.avg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum, diff, mul_sub, Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, mul_comm C (w j |>.weight i), mul_assoc, hid]
      rw [hfg]
      apply l1Norm_avg_le (w j) diff _ _ fun i _ => hk i
      intro i
      exact (hi i).sub ((htL k i).integrable (by norm_num) |>.const_mul ((k : ℝ) + 1)
        |>.congr (ae_of_all _ fun a => by
          have hp : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp [trunc]
          field_simp))
    have hmid : l1Norm μ (g n - g m) < ε / 2 := by
      apply (l1Norm_le_lp_two ((hg₂ n).sub (hg₂ m))).trans_lt
      rw [MemLp.toLp_sub (hg₂ n) (hg₂ m), he, he, ← smul_sub, norm_smul, Real.norm_of_nonneg hC.le]
      have hcoord := lp.norm_apply_le_norm (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
        ((w n).avg H - (w m).avg H) k
      simp only [dist_eq_norm] at hN
      calc
        _ ≤ C * ‖(w n).avg H - (w m).avg H‖ := mul_le_mul_of_nonneg_left hcoord hC.le
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left (hN n hn' m hm') hC
        _ = ε / 2 := by field_simp
    rw [dist_eq_norm, ← MemLp.toLp_sub (hf n) (hf m), ← l1Norm_lp_one ((hf n).sub (hf m))]
    have h₁ := l1Norm_sub_triangle ((hf n).integrable le_rfl) (hgf n) ((hf m).integrable le_rfl)
    have h₂ := l1Norm_sub_triangle (hgf n) (hgf m) ((hf m).integrable le_rfl)
    rw [l1Norm_sub_symm μ (g m) (f m)] at h₂
    linarith [hclose n, hclose m]
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hca
  refine ⟨w, B, (Lp.stronglyMeasurable B).measurable, (Lp.memLp B).integrable le_rfl, ?_⟩
  have hnlim := (tendsto_iff_dist_tendsto_zero.1 hB)
  convert hnlim using 1
  funext n
  rw [dist_eq_norm]
  calc
    _ = ‖((hf n).sub (Lp.memLp B)).toLp (f n - (B : A → ℝ))‖ :=
      l1Norm_lp_one ((hf n).sub (Lp.memLp B))
    _ = _ := by rw [MemLp.toLp_sub (hf n) (Lp.memLp B), Lp.toLp_coeFn]

end Compactness
end KingmanContinuous

namespace KingmanContinuous

open MeasureTheory.Measure

private structure Process (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  shift : ℝ → Ω → Ω
  f : ℝ → Ω → ℝ
  shift_meas : Measurable (Function.uncurry shift)
  f_meas : Measurable (Function.uncurry f)
  shift_zero : ∀ ω, shift 0 ω = ω
  shift_add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ ω, shift (s + t) ω = shift t (shift s ω)
  preserve : ∀ t, MeasurePreserving (shift t) μ μ
  f_zero : ∀ ω, f 0 ω = 0
  f_int : ∀ t, Integrable (f t) μ
  subadd : ∀ s t, 0 ≤ s → 0 ≤ t →
    f (s + t) ≤ᵐ[μ] fun ω => f s ω + f t (shift s ω)
  envelope : Ω → ℝ
  envelope_int : Integrable envelope μ
  upper : ∀ t, 0 ≤ t → t ≤ 1 → f t ≤ᵐ[μ] envelope
  c : ℝ
  rate : Tendsto (fun t : ℝ => (∫ ω, f t ω ∂μ) / t) atTop (𝓝 c)

private lemma mp_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {ρ : Measure B} {T : A → B} (hT : MeasurePreserving T ν ρ)
    {g : B → ℝ} (hg : AEStronglyMeasurable g ρ) :
    (∫ a, g (T a) ∂ν) = ∫ b, g b ∂ρ := by
  rw [← hT.map_eq] at hg ⊢
  exact (integral_map hT.measurable.aemeasurable hg).symm

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Process Ω μ)

private def Process.mean (t : ℝ) : ℝ := ∫ ω, P.f t ω ∂μ

private lemma Process.mean_subadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.mean (s+t) ≤ P.mean s + P.mean t := by
  have hi := (P.preserve s).integrable_comp_of_integrable (P.f_int t)
  exact (integral_mono_ae (P.f_int _) ((P.f_int _).add hi) (P.subadd s t hs ht)).trans_eq
    (by
      change (∫ ω, P.f s ω + (P.f t ∘ P.shift s) ω ∂μ) = _
      rw [integral_add (P.f_int _) hi]
      exact congrArg (P.mean s + ·) (mp_integral (P.preserve s) (P.f_int t).aestronglyMeasurable))

private lemma Process.mean_nsmul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    P.mean ((n : ℝ)*t) ≤ (n : ℝ)*P.mean t := by
  induction n with
  | zero => simp [Process.mean, P.f_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (P.mean_subadd (mul_nonneg (Nat.cast_nonneg _) ht) ht).trans (add_le_add_left ih _)

private lemma Process.mean_ge (t : ℝ) (ht : 0 ≤ t) : P.c * t ≤ P.mean t := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, Process.mean, P.f_zero]
  have htime : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * t) atTop atTop :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const h
  have hl := P.rate.comp htime
  have hh (n : ℕ) : (P.mean (((n : ℝ) + 1) * t)) / (((n : ℝ) + 1) * t) ≤ P.mean t / t := by
    have hmul := P.mean_nsmul t ht (n + 1)
    push_cast at hmul
    rw [div_le_div_iff₀ (mul_pos (by positivity) h) h]
    calc
      _ ≤ (((n : ℝ) + 1) * P.mean t) * t := mul_le_mul_of_nonneg_right hmul h.le
      _ = _ := by ring
  exact (le_div_iff₀ h).1 (le_of_tendsto hl (Eventually.of_forall hh))

private def Process.posMean (t : ℝ) : ℝ := ∫ ω, max (P.f t ω) 0 ∂μ

private lemma Process.posMean_subadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.posMean (s+t) ≤ P.posMean s + P.posMean t := by
  have hi (v : ℝ) : Integrable (fun ω => max (P.f v ω) 0) μ := (P.f_int v).sup (integrable_const (0 : ℝ))
  have hj := (P.preserve s).integrable_comp_of_integrable (hi t)
  apply (integral_mono_ae (hi _) ((hi s).add hj) ?_).trans_eq
  · change (∫ ω, max (P.f s ω) 0 + ((fun ω => max (P.f t ω) 0) ∘ P.shift s) ω ∂μ) = _
    rw [integral_add (hi s) hj]
    exact congrArg (P.posMean s + ·) (mp_integral (P.preserve s) (hi t).aestronglyMeasurable)
  · filter_upwards [P.subadd s t hs ht] with ω hω
    change max (P.f (s+t) ω) 0 ≤ max (P.f s ω) 0 + max (P.f t (P.shift s ω)) 0
    apply max_le
    · exact hω.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private lemma Process.posMean_radius (R : ℕ) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    P.posMean t ≤ (R : ℝ) * l1Norm μ P.envelope := by
  have hpos := l1Norm_nonneg μ P.envelope
  have hone {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) : P.posMean v ≤ l1Norm μ P.envelope := by
    apply integral_mono_ae ((P.f_int _).sup (integrable_const (0 : ℝ))) P.envelope_int.abs
    filter_upwards [P.upper v hv hv'] with ω h
    exact max_le (h.trans (le_abs_self _)) (abs_nonneg _)
  induction R generalizing t with
  | zero =>
    have : t = 0 := le_antisymm (by simpa using htR) ht
    subst t
    simp [Process.posMean, P.f_zero]
  | succ R ih =>
    by_cases h : t ≤ 1
    · apply (hone ht h).trans
      exact le_mul_of_one_le_left hpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) R])
    · have h1 : 0 ≤ t - 1 := by linarith
      have hR : t - 1 ≤ R := by push_cast at htR; linarith
      have h2 := P.posMean_subadd (by norm_num : 0 ≤ (1 : ℝ)) h1
      rw [show 1 + (t - 1) = t by ring] at h2
      push_cast
      linarith [hone (by norm_num : 0 ≤ (1 : ℝ)) le_rfl, ih h1 hR]

private lemma Process.l1Norm_radius (R : ℕ) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    l1Norm μ (P.f t) ≤ (R : ℝ) * (2 * l1Norm μ P.envelope + |P.c|) := by
  have he : (fun ω => |P.f t ω|) = (fun ω => 2 * max (P.f t ω) 0 - P.f t ω) := by
    funext ω
    rcases le_total (P.f t ω) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hmax : Integrable (fun ω => max (P.f t ω) 0) μ := (P.f_int t).sup (integrable_const 0)
  unfold l1Norm at ⊢
  rw [he, integral_sub (hmax.const_mul 2) (P.f_int _), integral_const_mul]
  change 2 * P.posMean t - P.mean t ≤ (R : ℝ) * (2 * l1Norm μ P.envelope + |P.c|)
  have hneg : -(P.c*t) ≤ (R : ℝ) * |P.c| := by
    calc
      _ = (-P.c)*t := by ring
      _ ≤ |P.c| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht
      _ ≤ _ := by rw [mul_comm (R : ℝ)]; exact mul_le_mul_of_nonneg_left htR (abs_nonneg _)
  linarith [P.posMean_radius R ht htR, P.mean_ge t ht]

private def window (μ : Measure Ω) (a b : ℝ) :=
  (volume.restrict (Ioc a b)).prod μ

private lemma measurable_timeIntegral {A : Type*} [MeasurableSpace A] {g : ℝ × A → ℝ}
    (hg : Measurable g) (a b : ℝ) (hab : a ≤ b) :
    Measurable fun x => ∫ t in a..b, g (t,x) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact (hg.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc a b))).measurable

private lemma integrable_window {g : ℝ → Ω → ℝ}
    (hm : Measurable (Function.uncurry g)) (hi : ∀ t, Integrable (g t) μ)
    {a b C : ℝ} (hb : ∀ t ∈ Ioc a b, l1Norm μ (g t) ≤ C) :
    Integrable (Function.uncurry g) (window μ a b) := by
  rw [window, integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ hi, ?_⟩
  have hm' : Measurable (fun t => ∫ ω, |g t ω| ∂μ) :=
    (((hm.norm).stronglyMeasurable.integral_prod_right' (ν := μ))).measurable
  apply (integrable_const (max C 0)).mono' hm'.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht => by
    change ‖l1Norm μ (g t)‖ ≤ max C 0
    rw [Real.norm_of_nonneg (l1Norm_nonneg μ (g t))]
    exact (hb t ht).trans (le_max_left _ _)

private lemma Process.integrable_f_window {a b : ℝ} (ha : 0 ≤ a) :
    Integrable (Function.uncurry P.f) (window μ a b) := by
  have hR (v : ℝ) (hv : v ∈ Ioc a b) : v ≤ (⌈b⌉₊ : ℝ) := hv.2.trans (Nat.le_ceil _)
  exact integrable_window P.f_meas P.f_int
    (fun v hv => P.l1Norm_radius _ (ha.trans hv.1.le) (hR v hv))

private lemma Process.integrable_mean {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn P.mean (Ioc a b) volume :=
  (P.integrable_f_window (b := b) ha).integral_prod_left

private lemma intervalIntegrable_of_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IntegrableOn f (Ioc a b) volume) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h

private lemma Process.mean_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable P.mean volume a b :=
  intervalIntegrable_of_Ioc hab (P.integrable_mean ha)

end Process
end KingmanContinuous

namespace KingmanContinuous

open MeasureTheory.Measure
open intervalIntegral

section Averages
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Process Ω μ)

private def Process.defect (t u : ℝ) (ω : Ω) : ℝ :=
  max (P.f t ω + P.f u (P.shift t ω) - P.f (t+u) ω) 0

private lemma Process.defect_eq {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    P.defect t u =ᵐ[μ] fun ω => P.f t ω + P.f u (P.shift t ω) - P.f (t+u) ω := by
  filter_upwards [P.subadd t u ht hu] with ω hω
  exact max_eq_left (sub_nonneg.2 hω)

private lemma Process.measurable_defect :
    Measurable (fun p : (ℝ × ℝ) × Ω => P.defect p.1.1 p.1.2 p.2) := by
  unfold Process.defect
  have hf := P.f_meas
  have ht := P.shift_meas
  exact
    ((hf.comp ((measurable_fst.fst).prodMk measurable_snd)).add
      (hf.comp ((measurable_fst.snd).prodMk (ht.comp (measurable_fst.fst.prodMk measurable_snd))))).sub
      (hf.comp ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd))
      |>.max measurable_const

private lemma Process.integrable_defect (t u : ℝ) : Integrable (P.defect t u) μ :=
  (((P.f_int t).add ((P.preserve t).integrable_comp_of_integrable (P.f_int u))).sub
    (P.f_int (t+u))).sup (integrable_const (0 : ℝ))

private def Process.defectMean (t u : ℝ) : ℝ := P.mean t + P.mean u - P.mean (t+u)

private lemma Process.integral_defect {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (∫ ω, P.defect t u ω ∂μ) = P.defectMean t u := by
  have hc := (P.preserve t).integrable_comp_of_integrable (P.f_int u)
  rw [MeasureTheory.integral_congr_ae (P.defect_eq ht hu)]
  change (∫ a, (P.f t + P.f u ∘ P.shift t) a - P.f (t+u) a ∂μ) = _
  rw [MeasureTheory.integral_sub ((P.f_int t).add hc) (P.f_int (t+u))]
  change (∫ a, P.f t a + (P.f u ∘ P.shift t) a ∂μ) - _ = _
  rw [MeasureTheory.integral_add (P.f_int t) hc]
  rw [show (∫ a, (P.f u ∘ P.shift t) a ∂μ) = P.mean u from
    mp_integral (P.preserve t) (P.f_int u).aestronglyMeasurable]
  rfl

private lemma Process.integrable_defect_window {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    Integrable (fun p : ℝ × Ω => P.defect t p.1 p.2) (window μ a b) := by
  let R : ℕ := ⌈t + max b 0⌉₊
  let C := (R : ℝ) * (2 * l1Norm μ P.envelope + |P.c|)
  have hb (v : ℝ) (hv : 0 ≤ v) (hvR : v ≤ R) : |P.mean v| ≤ C :=
    (abs_integral_le_integral_abs (f := P.f v)).trans (P.l1Norm_radius R hv hvR)
  apply integrable_window (g := P.defect t) (P.measurable_defect.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (P.integrable_defect t) (C := 3*C)
  intro u hu
  have hR : t + max b 0 ≤ R := Nat.le_ceil _
  have hu0 : 0 ≤ u := ha.trans hu.1.le
  have h_t := hb t ht (by linarith [le_max_right b 0])
  have h_u := hb u hu0 (by linarith [hu.2, le_max_left b 0])
  have h_tu := hb (t+u) (add_nonneg ht hu0) (by linarith [hu.2, le_max_left b 0])
  have hD (ω : Ω) : |P.defect t u ω| = P.defect t u ω := abs_of_nonneg (le_max_right _ _)
  rw [l1Norm, MeasureTheory.integral_congr_ae (ae_of_all _ hD), P.integral_defect ht hu0, Process.defectMean]
  linarith [le_abs_self (P.mean t), le_abs_self (P.mean u), neg_le_abs (P.mean (t+u))]

private def Process.block (t a b : ℝ) (ω : Ω) : ℝ := ∫ u in a..b, P.defect t u ω

private lemma Process.block_nonneg {t a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    0 ≤ P.block t a b ω :=
  intervalIntegral.integral_nonneg hab (fun _ _ => le_max_right _ _)

private lemma Process.block_meas (a b : ℝ) (hab : a ≤ b) :
    Measurable (fun p : ℝ × Ω => P.block p.1 a b p.2) := by
  exact measurable_timeIntegral
    (P.measurable_defect.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd))
    a b hab

private lemma Process.block_int {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (P.block t a b) μ := by
  unfold Process.block
  simp only [intervalIntegral.integral_of_le hab]
  exact
    (P.integrable_defect_window (b := b) ht ha).integral_prod_right

private lemma Process.block_mean {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ ω, P.block t a b ω ∂μ) = ∫ u in a..b, P.defectMean t u := by
  simp only [Process.block, integral_of_le hab]
  have hi := P.integrable_defect_window (b := b) ht ha
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact P.integral_defect ht (ha.trans hu.1.le)

private lemma Process.block_adjacent {t a b d : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    P.block t a b + P.block t b d =ᵐ[μ] P.block t a d := by
  filter_upwards [(P.integrable_defect_window (b := b) ht ha).prod_left_ae,
    (P.integrable_defect_window (b := d) ht (ha.trans hab)).prod_left_ae] with ω h₁ h₂
  exact integral_add_adjacent_intervals
    (intervalIntegrable_of_Ioc hab h₁) (intervalIntegrable_of_Ioc hbd h₂)

private def Process.averagedDefect (L t : ℝ) (ω : Ω) : ℝ := L⁻¹ * P.block t 0 L ω

private def Process.approxIncrement (L t : ℝ) (ω : Ω) : ℝ := P.f t ω - P.averagedDefect L t ω

private lemma Process.averagedDefect_int {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    Integrable (P.averagedDefect L t) μ := (P.block_int ht le_rfl hL).const_mul L⁻¹

private lemma Process.averagedDefect_meas {L : ℝ} (hL : 0 ≤ L) :
    Measurable (Function.uncurry (P.averagedDefect L)) := measurable_const.mul (P.block_meas 0 L hL)

private lemma Process.averagedDefect_nonneg {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (ω : Ω) : 0 ≤ P.averagedDefect L t ω :=
  mul_nonneg (inv_nonneg.2 hL) (P.block_nonneg hL ω)

private lemma Process.approxIncrement_int {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    Integrable (P.approxIncrement L t) μ := (P.f_int t).sub (P.averagedDefect_int hL ht)

private lemma Process.averagedDefect_mean {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    (∫ ω, P.averagedDefect L t ω ∂μ) = P.mean t +
      ((∫ u in 0..t, P.mean u) - ∫ u in L..L+t, P.mean u) / L := by
  have h₀ := P.mean_intervalIntegrable (b := L) le_rfl hL.le
  have h₁ := P.mean_intervalIntegrable (b := t) le_rfl ht
  have h₂ := P.mean_intervalIntegrable (b := L+t) hL.le (by linarith)
  have h₃ := P.mean_intervalIntegrable (b := t+L) ht (by linarith)
  have hi' : IntervalIntegrable (fun u => P.mean (t+u)) volume 0 L := by
    simpa using h₃.comp_add_left t
  have he := integral_add_adjacent_intervals h₀ h₂
  have he' := integral_add_adjacent_intervals h₁ h₃
  have hconst : IntervalIntegrable (fun _ : ℝ => P.mean t) volume 0 L := intervalIntegrable_const
  simp only [Process.averagedDefect, MeasureTheory.integral_const_mul]
  rw [P.block_mean ht le_rfl hL.le]
  change L⁻¹ * (∫ u in 0..L, (P.mean t + P.mean u) - P.mean (t+u)) = _
  rw [integral_sub (hconst.add h₀) hi', integral_add hconst h₀, intervalIntegral.integral_const,
    integral_comp_add_left P.mean t]
  simp only [zero_add, add_zero, smul_eq_mul, sub_zero] at *
  rw [add_comm t L] at he'
  rw [add_comm t L]
  have hL' := hL.ne'
  field_simp
  linarith

private lemma Process.linear_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, ∀ u ≥ L₀, 0 < u ∧ |P.mean u - P.c * u| ≤ δ*u := by
  have h := (Metric.tendsto_nhds.1 P.rate) δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  refine ⟨max R 1, fun u hu => ?_⟩
  have h₁ : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hu)
  refine ⟨h₁, ?_⟩
  have hh := hR u ((le_max_left R 1).trans hu)
  change dist (P.mean u / u) P.c < δ at hh
  rw [Real.dist_eq, show P.mean u / u - P.c = (P.mean u - P.c*u)/u by field_simp,
    abs_div, abs_of_pos h₁] at hh
  exact (div_lt_iff₀ h₁).1 hh |>.le

private lemma Process.mean_B_uniform (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ t ∈ Icc 0 R,
      |(∫ ω, P.averagedDefect L t ω ∂μ) - (P.mean t - P.c*t)| ≤ ε := by
  let K : ℝ := (⌈R⌉₊ : ℝ) * (2 * l1Norm μ P.envelope + |P.c|)
  let δ := ε / (4*(R+1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨r₀, hr₀⟩ := P.linear_growth δ hδ
  let D := (K + |P.c| * R) * R
  let L₀ := max (max 1 R) (max r₀ (2*D/ε))
  refine ⟨L₀, fun L hL t ht => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left 1 R).trans ((le_max_left _ _).trans hL)
  have hLR : R ≤ L := (le_max_right 1 R).trans ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hlD : 2*D/ε ≤ L := (le_max_right r₀ _).trans ((le_max_right _ _).trans hL)
  have hD : D ≤ ε*L/2 := by nlinarith [(div_le_iff₀ hε).1 hlD]
  have htL : L ≤ L+t := le_add_of_nonneg_right ht.1
  have hleft : |∫ u in 0..t, P.mean u| ≤ K*t := by
    rw [← Real.norm_eq_abs]
    have he := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := K) (f := P.mean) (by
      intro u hu
      rw [uIoc_of_le ht.1] at hu
      exact (abs_integral_le_integral_abs (f := P.f u)).trans
        (P.l1Norm_radius _ hu.1.le (hu.2.trans (ht.2.trans (Nat.le_ceil R)))))
    simpa [abs_of_nonneg ht.1] using he
  have hright : |∫ u in L..L+t, (P.mean u - P.c*L)| ≤ (δ*(L+R) + |P.c| * R)*t := by
    rw [← Real.norm_eq_abs]
    have he := norm_integral_le_of_norm_le_const (a := L) (b := L+t)
      (C := δ*(L+R) + |P.c| * R) (f := fun u => P.mean u - P.c*L) (by
      intro u hu
      rw [uIoc_of_le htL] at hu
      rw [Real.norm_eq_abs]
      have huB : u ≤ L+R := by linarith [hu.2, ht.2]
      have hug := (hr₀ u (((le_max_left r₀ _).trans ((le_max_right _ _).trans hL)).trans hu.1.le)).2
      calc
       |P.mean u - P.c*L| = |(P.mean u - P.c*u) + P.c*(u-L)| := by ring_nf
       _ ≤ |P.mean u - P.c*u| + |P.c*(u-L)| := abs_add_le ..
       _ ≤ δ*(L+R)+|P.c| * R := by
         rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.1.le)]
         exact add_le_add (hug.trans (mul_le_mul_of_nonneg_left huB hδ.le))
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
    simpa [abs_of_nonneg ht.1] using he
  have hdiff : (∫ ω, P.averagedDefect L t ω ∂μ) - (P.mean t - P.c*t) =
      ((∫ u in 0..t, P.mean u) - ∫ u in L..L+t, (P.mean u - P.c*L)) / L := by
    rw [P.averagedDefect_mean hL0 ht.1, integral_sub (P.mean_intervalIntegrable hL0.le htL)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    <;> ring
  have hK : 0 ≤ K := by dsimp [K]; positivity [l1Norm_nonneg μ P.envelope]
  have hh : 2*δ*R ≤ ε/2 := by
    have hp : 0 < 4*(R+1) := by linarith
    calc
      _ = (2*ε*R)/(4*(R+1)) := by dsimp [δ]; field_simp
      _ ≤ _ := (div_le_iff₀ hp).2 (by nlinarith)
  rw [hdiff, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  calc
    _ ≤ |∫ u in 0..t, P.mean u| + |∫ u in L..L+t, (P.mean u - P.c*L)| := abs_sub _ _
    _ ≤ K*t + (δ*(L+R) + |P.c| * R)*t := add_le_add hleft hright
    _ ≤ ε*L := by
      have hA : (K+|P.c| * R)*t ≤ D := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have hB : δ*(L+R)*t ≤ (2*δ*R)*L := by
         calc
           _ ≤ δ*(L+L)*R := mul_le_mul
             (mul_le_mul_of_nonneg_left (by linarith) hδ.le) ht.2 ht.1 (by positivity)
           _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_right hh hL0.le]

end Averages
end KingmanContinuous

namespace KingmanContinuous

open MeasureTheory.Measure
open intervalIntegral

private lemma ae_interval_sections {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Ω → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (h : ∀ t ∈ Ioc a b, f t =ᵐ[μ] g t) :
    (fun ω => ∫ t in a..b, f t ω) =ᵐ[μ] fun ω => ∫ t in a..b, g t ω := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioc a b), f t =ᵐ[μ] g t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ h
  have hs : MeasurableSet {z : ℝ × Ω | f z.1 z.2 = g z.1 z.2} :=
    measurableSet_eq_fun hf hg
  filter_upwards [(ae_ae_comm hs).1 hh] with ω hω
  simp only [integral_of_le hab]
  exact MeasureTheory.integral_congr_ae hω

section Errors
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Process Ω μ)

private lemma Process.defect_cocycle {t s u : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    P.defect (t+s) u =ᵐ[μ] fun ω => P.defect t (s+u) ω +
      P.defect s u (P.shift t ω) - P.defect t s ω := by
  have he := (P.preserve t).quasiMeasurePreserving.ae_eq_comp (P.defect_eq hs hu)
  filter_upwards [P.defect_eq (add_nonneg ht hs) hu, P.defect_eq ht (add_nonneg hs hu),
    he, P.defect_eq ht hs] with ω h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₃
  simp only [h₁, h₂, h₃, h₄, P.shift_add t s ht hs, add_assoc]
  ring

private lemma Process.block_cocycle {t s L : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    P.block (t+s) 0 L =ᵐ[μ] fun ω =>
      P.block t s (s+L) ω + P.block s 0 L (P.shift t ω) - L*P.defect t s ω := by
  let f (u : ℝ) (ω : Ω) := P.defect t (s+u) ω
  let g (u : ℝ) (ω : Ω) := P.defect s u (P.shift t ω)
  have hf : Measurable (Function.uncurry f) := P.measurable_defect.comp
    ((measurable_const.prodMk (measurable_const.add measurable_fst)).prodMk measurable_snd)
  have hg : Measurable (Function.uncurry g) := P.measurable_defect.comp
    ((measurable_const.prodMk measurable_fst).prodMk ((P.preserve t).measurable.comp measurable_snd))
  have hd : Measurable (P.defect t s) := P.measurable_defect.comp
    ((measurable_const (a := (t,s))).prodMk (measurable_id (α := Ω)))
  have hc : Measurable (Function.uncurry (fun u ω => f u ω + g u ω - P.defect t s ω)) :=
    (hf.add hg).sub (hd.comp measurable_snd)
  have hts : Measurable (Function.uncurry (P.defect (t+s))) :=
    P.measurable_defect.comp ((measurable_const (a := t+s) |>.prodMk measurable_fst).prodMk measurable_snd)
  have he := ae_interval_sections (μ := μ) hL hts hc
    (fun u hu => P.defect_cocycle ht hs hu.1.le)
  have hfa := (P.integrable_defect_window (b := s+L) ht hs).prod_left_ae
  have hga := ((P.preserve t).quasiMeasurePreserving.tendsto_ae.eventually
    ((P.integrable_defect_window (b := L) hs le_rfl).prod_left_ae))
  filter_upwards [he, hfa, hga] with ω hω hφ hγ
  change ∫ u in 0..L, P.defect (t+s) u ω = _
  rw [hω]
  have hφ' : IntervalIntegrable (fun u => P.defect t (s+u) ω) volume 0 L := by
    have hi := intervalIntegrable_of_Ioc (show s ≤ s+L by linarith) hφ
    simpa using hi.comp_add_left s
  have hγ' : IntervalIntegrable (fun u => P.defect s u (P.shift t ω)) volume 0 L :=
    intervalIntegrable_of_Ioc hL hγ
  rw [intervalIntegral.integral_sub (hφ'.add hγ') intervalIntegrable_const,
    intervalIntegral.integral_add hφ' hγ', integral_comp_add_left (fun u => P.defect t u ω) s,
    intervalIntegral.integral_const]
  simp [Process.block, smul_eq_mul]

private lemma Process.approxIncrement_cocycle_error {L t s : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (fun ω => P.approxIncrement L (t+s) ω - P.approxIncrement L t ω - P.approxIncrement L s (P.shift t ω)) =ᵐ[μ]
      fun ω => (P.block t 0 s ω - P.block t L (L+s) ω) / L := by
  filter_upwards [P.block_cocycle ht hs hL.le, P.defect_eq ht hs,
    P.block_adjacent ht le_rfl hs (by linarith : s ≤ s+L),
    P.block_adjacent ht le_rfl hL.le (by linarith : L ≤ L+s)] with ω hc hd hp hq
  simp only [Pi.add_apply] at hp hq
  have hb : P.block t s (s+L) ω =
      P.block t 0 L ω + P.block t L (L+s) ω - P.block t 0 s ω := by
    rw [add_comm s L]
    linarith [show P.block t 0 L ω + P.block t L (L+s) ω = P.block t 0 (L+s) ω from hq,
      show P.block t 0 s ω + P.block t s (L+s) ω = P.block t 0 (L+s) ω by simpa only [add_comm s L] using hp]
  rw [Process.approxIncrement, Process.approxIncrement, Process.approxIncrement]
  simp only [Process.averagedDefect, hc, hd, hb]
  field_simp
  <;> ring

private lemma Process.approxIncrement_error_le {L t s : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    l1Norm μ (fun ω => P.approxIncrement L (t+s) ω - P.approxIncrement L t ω - P.approxIncrement L s (P.shift t ω)) ≤
      (∫ ω, P.averagedDefect (L+s) t ω ∂μ) * (1+s/L) - (∫ ω, P.averagedDefect L t ω ∂μ) +
        (∫ ω, P.block t 0 s ω ∂μ) / L := by
  have hi := P.block_int ht le_rfl hs
  have hj := P.block_int ht hL.le (show L ≤ L+s by linarith)
  have hk := P.block_int ht le_rfl hL.le
  have hsum := P.block_adjacent ht le_rfl hL.le (show L ≤ L+s by linarith)
  have hsum' := MeasureTheory.integral_congr_ae hsum
  change (∫ a, P.block t 0 L a + P.block t L (L+s) a ∂μ) = _ at hsum'
  rw [MeasureTheory.integral_add hk hj] at hsum'
  rw [l1Norm_congr (P.approxIncrement_cocycle_error hL ht hs)]
  have hnonneg (ω : Ω) : 0 ≤ P.block t 0 s ω + P.block t L (L+s) ω :=
    add_nonneg (P.block_nonneg hs ω) (P.block_nonneg (by linarith) ω)
  calc
    _ ≤ ∫ ω, (P.block t 0 s ω + P.block t L (L+s) ω)/L ∂μ := by
      apply integral_mono ((hi.sub hj).div_const L).abs ((hi.add hj).div_const L)
      intro ω
      simp only [Pi.sub_apply, abs_div, abs_of_pos hL]
      apply div_le_div_of_nonneg_right _ hL.le
      simpa [abs_of_nonneg (P.block_nonneg hs ω),
        abs_of_nonneg (P.block_nonneg (show L ≤ L+s by linarith) ω)] using
        abs_sub (P.block t 0 s ω) (P.block t L (L+s) ω)
    _ = _ := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add hi hj]
      simp only [Process.averagedDefect, MeasureTheory.integral_const_mul]
      have hpos : 0 < L+s := by linarith
      rw [← hsum']
      field_simp [hL.ne', hpos.ne']
      <;> ring

private lemma Process.approxIncrement_error_uniform (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 R,
      l1Norm μ (fun ω => P.approxIncrement L (t+s) ω - P.approxIncrement L t ω - P.approxIncrement L s (P.shift t ω)) ≤ ε := by
  let K : ℝ := (⌈2*R⌉₊ : ℝ) * (2*l1Norm μ P.envelope + |P.c|)
  have hK : 0 ≤ K := by dsimp [K]; positivity [l1Norm_nonneg μ P.envelope]
  have hk (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 2*R) : |P.mean v| ≤ K :=
    (abs_integral_le_integral_abs (f := P.f v)).trans
      (P.l1Norm_radius _ hv (hv'.trans (Nat.le_ceil _)))
  let C := 3*K*R + (K+|P.c| * R)*R
  obtain ⟨L₁, hL₁⟩ := P.mean_B_uniform R (ε/8) hR (by positivity)
  refine ⟨max (max 1 R) (max L₁ (2*C/ε)), fun L hL t ht s hs => ?_⟩
  have hpos : 0 < L := zero_lt_one.trans_le ((le_max_left 1 R).trans ((le_max_left _ _).trans hL))
  have hLR : R ≤ L := (le_max_right 1 R).trans ((le_max_left _ _).trans hL)
  have hbound : C/L ≤ ε/2 := (div_le_iff₀ hpos).2 (by
    have hC := (div_le_iff₀ hε).1 ((le_max_right L₁ _).trans ((le_max_right _ _).trans hL))
    linarith)
  have hL2 : L₁ ≤ L := (le_max_left L₁ _).trans ((le_max_right _ _).trans hL)
  have hb := abs_le.1 (hL₁ L hL2 t ht)
  have hb' := abs_le.1 (hL₁ (L+s) (hL2.trans (le_add_of_nonneg_right hs.1)) t ht)
  have hstart : (∫ ω, P.block t 0 s ω ∂μ) ≤ 3*K*R := by
    rw [P.block_mean ht.1 le_rfl hs.1]
    have f (x : ℝ) (hx : x ∈ uIoc 0 s) : ‖P.defectMean t x‖ ≤ 3*K := by
      rw [uIoc_of_le hs.1] at hx
      unfold Process.defectMean
      calc
        _ ≤ |P.mean t| + |P.mean x| + |P.mean (t+x)| := by
          simpa only [Real.norm_eq_abs] using
            (abs_sub (P.mean t + P.mean x) (P.mean (t+x))).trans
              (add_le_add_left (abs_add_le (P.mean t) (P.mean x)) _)
        _ ≤ _ := by
          have h₁ := hk t ht.1 (by linarith [ht.2])
          have h₂ := hk x hx.1.le (by linarith [hx.2, hs.2])
          have h₃ := hk (t+x) (by linarith [ht.1, hx.1]) (by linarith [ht.2, hx.2, hs.2])
          linarith
    exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const f).trans
      (by rw [sub_zero, abs_of_nonneg hs.1]; gcongr; exact hs.2))
  have hρ : 0 ≤ s/L := div_nonneg hs.1 hpos.le
  have hρ₁ : s/L ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hs.2.trans hLR)
  have hms : P.mean t - P.c*t ≤ K+|P.c| * R := by
    have h₁ := (le_abs_self _).trans (hk t ht.1 (by linarith [ht.2]))
    have h₂ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg P.c)
    have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs P.c) ht.1
    linarith
  have hr : (P.mean t-P.c*t)*(s/L) ≤ ((K+|P.c| * R)*R)/L := by
    simp only [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact mul_le_mul hms hs.2 hs.1 (by positivity)
  refine (P.approxIncrement_error_le hpos ht.1 hs.1).trans ?_
  have hX := mul_le_mul_of_nonneg_right hb'.2 (by linarith : 0 ≤ 1+s/L)
  have hY := div_le_div_of_nonneg_right hstart hpos.le
  have hmain : (3*K*R)/L + ((K+|P.c| * R)*R)/L ≤ ε/2 := by
    rw [← add_div]
    exact hbound
  nlinarith [mul_le_mul_of_nonneg_left hρ₁ (show 0 ≤ ε/8 by positivity)]

private lemma Process.approxIncrement_partition_error (m : ℕ) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ t ∈ Icc 0 R,
      l1Norm μ (fun ω => P.approxIncrement L ((m : ℝ)*t) ω -
        ∑ i ∈ Finset.range m, P.approxIncrement L t (P.shift ((i : ℝ)*t) ω)) ≤ (m : ℝ)*δ := by
  let S := (m+1 : ℝ)*R
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨L₀, h₀⟩ := P.approxIncrement_error_uniform S δ hS hδ
  refine ⟨max L₀ 1, fun L hL t ht => ?_⟩
  have h₁ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL' : 0 ≤ L := (zero_le_one.trans (le_max_right _ _)).trans hL
  have hsmall : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans (by
    dsimp [S]
    nlinarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have hstep (k : ℕ) (hk : k ≤ m) :
      l1Norm μ (fun ω => P.approxIncrement L ((k : ℝ)*t) ω -
        ∑ i ∈ Finset.range k, P.approxIncrement L t (P.shift ((i : ℝ)*t) ω)) ≤ (k : ℝ)*δ := by
    induction k with
    | zero =>
      have h₀z (ω : Ω) : P.approxIncrement L 0 ω = 0 := by
        simp [Process.approxIncrement, Process.averagedDefect, Process.block, Process.defect, P.f_zero, P.shift_zero]
      simp [l1Norm, h₀z]
    | succ k ih =>
      let U (j : ℕ) (ω : Ω) := ∑ i ∈ Finset.range j, P.approxIncrement L t (P.shift ((i : ℝ)*t) ω)
      have hu (j : ℕ) : Integrable (U j) μ := integrable_finsetSum _ fun i _ =>
        (P.preserve _).integrable_comp_of_integrable (P.approxIncrement_int hL' ht.1)
      have hk0 : 0 ≤ (k : ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1
      let v := (k : ℝ)*t
      have hks : v ∈ Icc 0 S := ⟨hk0, by
        dsimp [v, S]
        have hm : (k : ℝ) ≤ m+1 := by exact_mod_cast (le_trans (Nat.le_succ k) (le_trans hk (Nat.le_succ m)))
        exact mul_le_mul hm ht.2 ht.1 (by positivity)⟩
      have hz := h₀ L h₁ v hks t hsmall
      let f := P.approxIncrement L (v+t)
      let g := P.approxIncrement L v + (P.approxIncrement L t ∘ P.shift v)
      let V := U k + (P.approxIncrement L t ∘ P.shift v)
      have hg : Integrable g μ := (P.approxIncrement_int hL' hk0).add
        ((P.preserve _).integrable_comp_of_integrable (P.approxIncrement_int hL' ht.1))
      have hV : Integrable V μ := (hu k).add ((P.preserve _).integrable_comp_of_integrable (P.approxIncrement_int hL' ht.1))
      have htr := l1Norm_sub_triangle (P.approxIncrement_int (t := v+t) hL' (by positivity [ht.1, hk0])) hg hV
      have he₁ : f - g = fun ω => P.approxIncrement L (v+t) ω - P.approxIncrement L v ω - P.approxIncrement L t (P.shift v ω) := by
        funext; simp [f,g, sub_sub]
      have he₂ : g - V = P.approxIncrement L v - U k := by funext; simp [g,V]
      rw [he₁, he₂] at htr
      have he₃ : f - V = fun ω => P.approxIncrement L (((k+1 : ℕ) : ℝ)*t) ω - U (k+1) ω := by
        funext ω
        simp [f,V,U,Finset.sum_range_succ,v,add_mul]
      rw [he₃] at htr
      have hih : l1Norm μ (P.approxIncrement L v - U k) ≤ (k : ℝ)*δ := ih (Nat.le_of_succ_le hk)
      apply htr.trans
      push_cast
      linarith
  exact hstep m le_rfl

end Errors
end KingmanContinuous

namespace KingmanContinuous

open MeasureTheory.Measure
open intervalIntegral

private def unitTime : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure unitTime :=
  ⟨by simp [unitTime, Real.volume_Ioc]⟩

private def unitWindow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (ℝ × Ω) :=
  unitTime.prod μ

private instance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (unitWindow μ) := by unfold unitWindow; infer_instance

private lemma l1Norm_of_eLpNorm_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {g : A → ℝ} {ε : ℝ} (hg : AEStronglyMeasurable g μ) (he : 0 ≤ ε)
    (h : eLpNorm g 1 μ ≤ ENNReal.ofReal ε) : l1Norm μ g ≤ ε := by
  rw [l1Norm, show (fun x => |g x|) = fun x => ‖g x‖ by rfl,
    integral_norm_eq_lintegral_enorm hg, ← eLpNorm_one_eq_lintegral_enorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal he)

private lemma small_sets_for_finite {A I : Type*} [MeasurableSpace A] [Finite I]
    {μ : Measure A} [IsFiniteMeasure μ] {f : I → A → ℝ} (hi : ∀ i, Integrable (f i) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ i S, MeasurableSet S → μ.real S ≤ δ →
      l1Norm (μ.restrict S) (f i) ≤ ε := by
  have hu := unifIntegrable_finite (μ := μ) (f := f) (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    (by norm_num) (fun i => memLp_one_iff_integrable.2 (hi i))
  obtain ⟨δ, hδ, hd⟩ := hu hε
  refine ⟨δ, hδ, fun i S hS hμS => ?_⟩
  apply l1Norm_of_eLpNorm_le ((hi i).mono_measure restrict_le_self).aestronglyMeasurable hε.le
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS]
  exact hd i S hS (by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
    exact ENNReal.ofReal_le_ofReal hμS)

section Uniform
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Process Ω μ)

private lemma unitWindow_expect_le {g : ℝ × Ω → ℝ} (hg : Integrable g (unitWindow μ))
    {C : ℝ} (h : ∀ t ∈ Ioc (0 : ℝ) 1, (∫ ω, g (t,ω) ∂μ) ≤ C) :
    (∫ z, g z ∂unitWindow μ) ≤ C := by
  rw [unitWindow, integral_prod g hg]
  have hi : Integrable (fun _ : ℝ => C) unitTime := integrable_const C
  have hh : (fun t => ∫ ω, g (t,ω) ∂μ) ≤ᵐ[unitTime] fun _ => C := by
    change ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), (∫ ω, g (t,ω) ∂μ) ≤ C
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ h
  exact (integral_mono_ae hg.integral_prod_left hi hh).trans_eq (by simp)

private def Process.skew (k : ℕ) (p : ℝ × Ω) : ℝ × Ω :=
    (p.1, P.shift ((k : ℝ)*p.1) p.2)

private lemma Process.skew_preserving (k : ℕ) :
    MeasurePreserving (P.skew k) (unitWindow μ) (unitWindow μ) := by
  have hm : Measurable (P.skew k) := measurable_fst.prodMk (P.shift_meas.comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS, unitWindow,
    Measure.prod_apply (hm hS), Measure.prod_apply hS]
  apply lintegral_congr
  intro t
  have hsec : MeasurableSet (Prod.mk t ⁻¹' S) := (measurable_const.prodMk (measurable_id (α := Ω))) hS
  change μ (P.shift ((k : ℝ)*t) ⁻¹' (Prod.mk t ⁻¹' S)) = _
  rw [← Measure.map_apply (P.preserve _).measurable hsec, (P.preserve _).map_eq]

private lemma Process.dilated_B_int {L m : ℝ} (hL : 0 ≤ L) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ × Ω => P.averagedDefect L (m*z.1) z.2) (unitWindow μ) := by
  have he : ∀ᵐ t ∂unitTime, Integrable (P.averagedDefect L (m*t)) μ := by
    rw [unitTime, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht => P.averagedDefect_int hL (mul_nonneg hm ht.1.le)
  let R : ℕ := ⌈m+L⌉₊
  let C : ℝ := (R : ℝ)*(2*l1Norm μ P.envelope + |P.c|)
  have hC : 0 ≤ C := by dsimp [C]; positivity [l1Norm_nonneg μ P.envelope]
  have hmean (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ m+L) : |P.mean v| ≤ C :=
    (abs_integral_le_integral_abs (f := P.f v)).trans (P.l1Norm_radius _ hv (hv'.trans (Nat.le_ceil _)))
  have hB (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : l1Norm μ (P.averagedDefect L (m*t)) ≤ 3*C := by
    have hn : 0 ≤ m*t := mul_nonneg hm ht.1.le
    have hnm : m*t ≤ m := by simpa using mul_le_mul_of_nonneg_left ht.2 hm
    rcases eq_or_lt_of_le hL with h | h
    · simp [← h, l1Norm, Process.averagedDefect, hC]
    · rw [l1Norm, MeasureTheory.integral_congr_ae (ae_of_all _ (fun ω => abs_of_nonneg
        (P.averagedDefect_nonneg hL (m*t) ω)))]
      simp only [Process.averagedDefect, MeasureTheory.integral_const_mul]
      rw [P.block_mean hn le_rfl hL]
      have hnorm : |∫ u in 0..L, P.defectMean (m*t) u| ≤ (3*C)*L := by
        rw [← Real.norm_eq_abs]
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
          (f := P.defectMean (m*t)) (C := 3*C) (by
          intro u hu
          rw [uIoc_of_le hL] at hu
          have h₁ := hmean (m*t) hn (by linarith)
          have h₂ := hmean u hu.1.le (by linarith [hu.2])
          have h₃ := hmean (m*t+u) (by linarith [hu.1]) (by linarith [hu.2])
          apply (abs_sub _ _).trans
          apply (add_le_add_left (abs_add_le _ _) _).trans
          linarith)
        rw [sub_zero, abs_of_nonneg hL] at hbound
        exact hbound
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ h).2 ((le_abs_self _).trans hnorm)
  let g : ℝ × Ω → ℝ := fun z => P.averagedDefect L (m*z.1) z.2
  have hg : Measurable g := (P.averagedDefect_meas hL).comp (measurable_const.mul measurable_fst |>.prodMk measurable_snd)
  rw [unitWindow, integrable_prod_iff hg.aestronglyMeasurable]
  refine ⟨he, ?_⟩
  apply (integrable_const (3*C)).mono' hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [unitTime, ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun t ht => ?_
  change ‖l1Norm μ (P.averagedDefect L (m*t))‖ ≤ 3*C
  rw [Real.norm_of_nonneg (l1Norm_nonneg _ _)]
  exact hB t ht

private lemma Process.dilated_f_int {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun z : ℝ × Ω => P.f (m*z.1) z.2) (unitWindow μ) := by
  let R : ℕ := ⌈m⌉₊
  have ht (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : m*v ≤ (R : ℝ) :=
    (by simpa using mul_le_mul_of_nonneg_left hv.2 hm : m*v ≤ m).trans (Nat.le_ceil _)
  exact integrable_window (g := fun t => P.f (m*t))
    (P.f_meas.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
    (fun t => P.f_int _) (fun v hv => P.l1Norm_radius _ (mul_nonneg hm hv.1.le) (ht v hv))

private lemma Process.defect_mean_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 0, P.mean t - P.c*t ≤ C + δ*t := by
  obtain ⟨L₀, hL₀⟩ := P.linear_growth δ hδ
  let R : ℕ := ⌈L₀⌉₊
  let K := (R : ℝ) * (2*l1Norm μ P.envelope + |P.c|)
  use K + |P.c| * R
  constructor
  · dsimp [K]; positivity [l1Norm_nonneg μ P.envelope]
  intro t ht
  by_cases h : L₀ ≤ t
  · have he := (le_abs_self _).trans (hL₀ t h).2
    exact he.trans (le_add_of_nonneg_left (by dsimp [K]; positivity [l1Norm_nonneg μ P.envelope]))
  · have hR : t ≤ (R : ℝ) := (le_of_not_ge h).trans (Nat.le_ceil _)
    have he₁ := (le_abs_self (P.mean t)).trans ((abs_integral_le_integral_abs (f := P.f t)).trans
      (P.l1Norm_radius _ ht hR))
    have he₂ : - P.c*t ≤ |P.c| * R :=
      (mul_le_mul_of_nonneg_right (neg_le_abs P.c) ht).trans
        (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
    change P.mean t - P.c*t ≤ K + |P.c| * R + δ*t
    linarith [mul_nonneg hδ.le ht]

/-- Integrating over all the shifted preimages gives uniform control of the mass on small sets. -/
private lemma Process.small_large_B {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∃ δ > (0 : ℝ), ∀ L ≥ L₀, ∀ A, MeasurableSet A →
      (unitWindow μ).real A ≤ δ →
        (∫ z in A, P.averagedDefect L z.1 z.2 ∂unitWindow μ) ≤ ε := by
  let ν := unitWindow μ
  obtain ⟨C, hC, hC'⟩ := P.defect_mean_growth (ε/8) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (8*C/ε + 1)
  have hm : 0 < (M : ℝ) := by
    have : 0 ≤ 8*C/ε := by positivity
    linarith
  have hCM : C ≤ ε*(M : ℝ)/8 := by
    have h := (div_le_iff₀ hε).1 (show 8*C/ε ≤ (M : ℝ) by linarith)
    linarith
  obtain ⟨L₁, hL₁⟩ := P.mean_B_uniform (M : ℝ) (ε*(M : ℝ)/8) hm.le (by positivity)
  obtain ⟨L₂, hL₂⟩ := P.approxIncrement_partition_error M 1 (ε/8) zero_le_one (by positivity)
  let D (z : ℝ × Ω) : ℝ :=
    (∑ i ∈ Finset.range M, P.f z.1 (P.shift ((i : ℝ)*z.1) z.2)) - P.f ((M : ℝ)*z.1) z.2
  have hD : Integrable D ν := by
    apply Integrable.sub
    · exact integrable_finsetSum _ fun i _ => (P.skew_preserving i).integrable_comp_of_integrable
        (P.integrable_f_window (b := 1) (show 0 ≤ (0 : ℝ) by rfl))
    · exact P.dilated_f_int hm.le
  obtain ⟨d, hd, hd'⟩ := small_sets_for_finite (I := Unit) (fun _ => hD)
      (show 0 < ε*(M : ℝ)/2 by positivity)
  refine ⟨max (max L₁ L₂) 1, d/(M : ℝ), div_pos hd hm, ?_⟩
  intro L hL A hA hνA
  have hL' : 0 ≤ L := zero_le_one.trans ((le_max_right _ _).trans hL)
  have hL₁' := (le_max_left L₁ L₂).trans ((le_max_left _ _).trans hL)
  have hL₂' := (le_max_right L₁ L₂).trans ((le_max_left _ _).trans hL)
  let b (z : ℝ × Ω) := P.averagedDefect L z.1 z.2
  have hbi : Integrable b ν := by
    simpa only [one_mul] using P.dilated_B_int (m := 1) hL' zero_le_one
  have hbn (z : ℝ × Ω) : 0 ≤ b z := P.averagedDefect_nonneg hL' _ _
  let U := ⋃ i ∈ Finset.range M, P.skew i ⁻¹' A
  have hU : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ =>
    (P.skew_preserving i).measurable hA)
  have hUν : ν.real U ≤ d := by
    calc
      _ ≤ ∑ i ∈ Finset.range M, ν.real (P.skew i ⁻¹' A) := measureReal_biUnion_finset_le _ _
      _ = (M : ℝ) * ν.real A := by
        have h (i : ℕ) : ν.real (P.skew i ⁻¹' A) = ν.real A := by
          simp only [measureReal_def]
          rw [← Measure.map_apply (P.skew_preserving i).measurable hA, (P.skew_preserving i).map_eq]
        simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ d := by nlinarith [(le_div_iff₀ hm).1 hνA]
  let E (z : ℝ × Ω) := P.approxIncrement L ((M : ℝ)*z.1) z.2 -
    ∑ i ∈ Finset.range M, P.approxIncrement L z.1 (P.shift ((i : ℝ)*z.1) z.2)
  have hiZ : Integrable (fun z : ℝ × Ω => P.approxIncrement L z.1 z.2) ν :=
    (P.integrable_f_window (b := 1) (show 0 ≤ (0 : ℝ) by rfl)).sub hbi
  have hiB := P.dilated_B_int (m := (M : ℝ)) hL' hm.le
  have hE : Integrable E ν :=
    ((P.dilated_f_int hm.le).sub hiB).sub
      (integrable_finsetSum _ fun i _ => (P.skew_preserving i).integrable_comp_of_integrable hiZ)
  have hEmean : l1Norm ν E ≤ (M : ℝ)*(ε/8) :=
    unitWindow_expect_le hE.abs fun t ht => hL₂ L hL₂' t ⟨ht.1.le, ht.2⟩
  have hBmean : (∫ z : ℝ × Ω, P.averagedDefect L ((M : ℝ)*z.1) z.2 ∂ν) ≤ 3*(M : ℝ)*(ε/8) := by
    apply unitWindow_expect_le hiB
    intro t ht
    have htM : (M : ℝ)*t ≤ M := by simpa using mul_le_mul_of_nonneg_left ht.2 hm.le
    have ht0 : 0 ≤ (M : ℝ)*t := mul_nonneg hm.le ht.1.le
    have h₁ := (abs_le.1 (hL₁ L hL₁' _ ⟨ht0, htM⟩)).2
    have h₂ := hC' _ ht0
    linarith [mul_le_mul_of_nonneg_left htM (show 0 ≤ ε/8 by positivity)]
  have hsum (z : ℝ × Ω) : ∑ i ∈ Finset.range M, b (P.skew i z) =
      D z + P.averagedDefect L ((M : ℝ)*z.1) z.2 + E z := by
    simp only [b, Process.skew, D, E, Process.approxIncrement, Finset.sum_sub_distrib]
    ring
  have hA_le (i : ℕ) (hi : i ∈ Finset.range M) :
      (∫ z in A, b z ∂ν) ≤ ∫ z in U, b (P.skew i z) ∂ν := by
    have hp := (P.skew_preserving i).restrict_preimage hA
    rw [← mp_integral hp (hbi.mono_measure restrict_le_self).aestronglyMeasurable]
    exact integral_mono_measure (restrict_mono (subset_biUnion_of_mem hi) le_rfl)
      (ae_of_all _ fun z => hbn (P.skew i z))
      (((P.skew_preserving i).integrable_comp_of_integrable hbi).mono_measure restrict_le_self)
  have hsum_int : ∀ i ∈ Finset.range M, Integrable (fun z => b (P.skew i z)) (ν.restrict U) :=
    fun i _ => ((P.skew_preserving i).integrable_comp_of_integrable hbi).mono_measure restrict_le_self
  have hI := Finset.sum_le_sum hA_le
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hI
  rw [← integral_finsetSum _ hsum_int] at hI
  have hD' := hD.mono_measure (restrict_le_self (s := U))
  have hB' := hiB.mono_measure (restrict_le_self (s := U))
  have hE' := hE.mono_measure (restrict_le_self (s := U))
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hsum)] at hI
  change _ ≤ ∫ a in U, (D + (fun z : ℝ × Ω => P.averagedDefect L ((M : ℝ)*z.1) z.2)) a + E a ∂ν at hI
  rw [MeasureTheory.integral_add (hD'.add hB') hE'] at hI
  change _ ≤ (∫ a in U, D a + P.averagedDefect L ((M : ℝ)*a.1) a.2 ∂ν) + _ at hI
  rw [MeasureTheory.integral_add hD' hB'] at hI
  have hex : (∫ z in U, E z ∂ν) ≤ l1Norm ν E := ((le_abs_self _).trans
    (abs_integral_le_integral_abs (μ := ν.restrict U))).trans
      (integral_mono_measure restrict_le_self (ae_of_all _ fun z => abs_nonneg (E z)) hE.abs)
  have hbU := integral_mono_measure (restrict_le_self (μ := ν) (s := U))
    (ae_of_all _ fun z => P.averagedDefect_nonneg hL' _ _) hiB
  have hDU := (le_abs_self _).trans
    ((abs_integral_le_integral_abs (μ := ν.restrict U)).trans (hd' () U hU hUν))
  apply le_of_mul_le_mul_left _ hm
  linarith

private def horizon (n : ℕ) : ℝ := (n : ℝ)+1

private lemma Process.averagedDefect_tail_bound (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ∀ n,
    l1Norm (unitWindow μ) (fun z => P.averagedDefect (horizon n) z.1 z.2 -
      min (P.averagedDefect (horizon n) z.1 z.2) ((k : ℝ)+1)) ≤ ε := by
  let ν := unitWindow μ
  let b (n : ℕ) (z : ℝ × Ω) := P.averagedDefect (horizon n) z.1 z.2
  have hn (n : ℕ) (z : ℝ × Ω) : 0 ≤ b n z :=
    P.averagedDefect_nonneg (by dsimp [horizon]; positivity) _ _
  have hi (n : ℕ) : Integrable (b n) ν := by
    simpa only [one_mul] using P.dilated_B_int (m := 1)
      (L := horizon n) (by dsimp [horizon]; positivity) zero_le_one
  obtain ⟨L₀, d, hd, hsmall⟩ := P.small_large_B hε
  let N : ℕ := ⌈L₀⌉₊
  obtain ⟨d', hd', hsmall'⟩ := small_sets_for_finite (I := Fin N) (fun i => hi i.val) hε
  have hs (n : ℕ) (A : Set (ℝ × Ω)) (hA : MeasurableSet A) (hνA : ν.real A ≤ min d d') :
      (∫ z in A, b n z ∂ν) ≤ ε := by
    by_cases h : n < N
    · exact (le_abs_self _).trans ((abs_integral_le_integral_abs (μ := ν.restrict A)).trans
        (hsmall' ⟨n,h⟩ A hA (hνA.trans (min_le_right _ _))))
    · apply hsmall (horizon n) _ A hA (hνA.trans (min_le_left _ _))
      exact (Nat.le_ceil L₀).trans (by
        dsimp [horizon]; push_cast; linarith [Nat.cast_le (α := ℝ).2 (le_of_not_gt h)])
  obtain ⟨L₁, hL₁⟩ := P.mean_B_uniform 1 1 zero_le_one one_pos
  obtain ⟨C₀, hC₀, hg⟩ := P.defect_mean_growth 1 one_pos
  let N₁ : ℕ := ⌈L₁⌉₊
  let C₁ := C₀ + 2 + ∑ i ∈ Finset.range N₁, ∫ z, b i z ∂ν
  have hnn (i : ℕ) : 0 ≤ ∫ z, b i z ∂ν := integral_nonneg (hn i)
  have hb (n : ℕ) : (∫ z, b n z ∂ν) ≤ C₁ := by
    by_cases h : n < N₁
    · have h₁ := Finset.single_le_sum (f := fun i => ∫ z, b i z ∂ν)
        (fun i _ => hnn i) (Finset.mem_range.2 h)
      dsimp [C₁]
      linarith
    · have hL : L₁ ≤ horizon n := (Nat.le_ceil L₁).trans (by
        dsimp [horizon]; linarith [Nat.cast_le (α := ℝ).2 (le_of_not_gt h)])
      have h₂ : (∫ z, b n z ∂ν) ≤ C₀+2 := by
        apply unitWindow_expect_le (hi n)
        intro t ht
        have he := (abs_le.1 (hL₁ (horizon n) hL t ⟨ht.1.le, ht.2⟩)).2
        change (∫ ω, P.averagedDefect (horizon n) t ω ∂μ) ≤ _
        linarith [hg t ht.1.le, ht.2]
      exact h₂.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn i))
  let d₀ := min d d'
  have hd₀ : 0 < d₀ := lt_min hd hd'
  obtain ⟨k, hk⟩ := exists_nat_gt (C₁/d₀)
  refine ⟨k, fun n => ?_⟩
  let K := (k : ℝ)+1
  let A := {z | K ≤ b n z}
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : MeasurableSet A := measurableSet_le measurable_const (P.averagedDefect_meas (by dsimp [horizon]; positivity))
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hn n)) (hi n) K
  have hsA : ν.real A ≤ d₀ := by
    have h₁ : C₁ ≤ K*d₀ := (div_le_iff₀ hd₀).1 (by dsimp [K]; linarith)
    exact le_of_mul_le_mul_left ((hMarkov.trans (hb n)).trans (by simpa [mul_comm] using h₁)) hK
  have htr_int : Integrable (fun z => b n z - min (b n z) K) ν :=
    (hi n).sub ((hi n).inf (integrable_const K))
  change l1Norm ν (fun z => b n z - min (b n z) K) ≤ ε
  apply le_trans _ (hs n A hA hsA)
  rw [← MeasureTheory.integral_indicator hA]
  apply integral_mono htr_int.abs ((hi n).indicator hA)
  intro z
  change |b n z - min (b n z) K| ≤ A.indicator (b n) z
  by_cases hz : z ∈ A
  · have hz' : K ≤ b n z := hz
    rw [Set.indicator_of_mem hz, min_eq_right hz', abs_of_nonneg (sub_nonneg.2 hz')]
    linarith
  · have hz' : ¬ K ≤ b n z := hz
    rw [Set.indicator_of_notMem hz, min_eq_left (lt_of_not_ge hz').le, sub_self, abs_zero]

end Uniform
end KingmanContinuous

namespace KingmanContinuous

open MeasureTheory.Measure
open intervalIntegral

private lemma l1Norm_add {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : l1Norm μ (f+g) ≤ l1Norm μ f + l1Norm μ g := by
  unfold l1Norm
  rw [← MeasureTheory.integral_add hf.abs hg.abs]
  apply integral_mono (hf.add hg).abs (hf.abs.add hg.abs)
  exact fun a => abs_add_le (f a) (g a)

private lemma l1Norm_smul {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (c : ℝ) (f : A → ℝ) : l1Norm μ (c • f) = |c| * l1Norm μ f := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, MeasureTheory.integral_const_mul]

private lemma l1Norm_mono_measure {A : Type*} [MeasurableSpace A] {μ ν : Measure A}
    (h : μ ≤ ν) {f : A → ℝ} (hf : Integrable f ν) : l1Norm μ f ≤ l1Norm ν f :=
  integral_mono_measure h (ae_of_all _ fun x => abs_nonneg (f x)) hf.abs

private lemma l1Norm_mp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {T : A → B} (hT : MeasurePreserving T μ ν)
    {f : B → ℝ} (hf : Integrable f ν) :
    l1Norm μ (f ∘ T) = l1Norm ν f := mp_integral hT hf.abs.aestronglyMeasurable

private lemma l1Norm_eq_zero_ae {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
    (hf : Integrable f μ) (h : l1Norm μ f = 0) : f =ᵐ[μ] 0 := by
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun a => abs_nonneg (f a)) hf.abs).1 h
  exact h₀.mono fun a ha => abs_eq_zero.1 ha

private lemma l1Norm_tendsto_lp {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : ℕ → A → ℝ} {g : A → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => l1Norm μ (f n-g)) atTop (𝓝 0)) :
    Tendsto (fun n => (memLp_one_iff_integrable.2 (hf n)).toLp (f n)) atTop
      (𝓝 ((memLp_one_iff_integrable.2 hg).toLp g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  convert h using 1
  funext n
  rw [dist_eq_norm, ← MemLp.toLp_sub (memLp_one_iff_integrable.2 (hf n))
    (memLp_one_iff_integrable.2 hg), ← l1Norm_lp_one]

private lemma ae_le_of_lass_tendsto {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : ℕ → A → ℝ} {g k : A → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (hk : Integrable k μ)
    (h : Tendsto (fun n => l1Norm μ (f n-g)) atTop (𝓝 0))
    (hle : ∀ n, f n ≤ᵐ[μ] k) : g ≤ᵐ[μ] k := by
  let m (n : ℕ) := memLp_one_iff_integrable.2 (hf n)
  let u := memLp_one_iff_integrable.2 hg
  let v := memLp_one_iff_integrable.2 hk
  have hlp (n : ℕ) : (m n).toLp (f n) ≤ v.toLp k :=
    (Lp.coeFn_le _ _).1 ((MemLp.coeFn_toLp _).trans_le ((hle n).trans_eq (MemLp.coeFn_toLp _).symm))
  have hgk := le_of_tendsto (l1Norm_tendsto_lp hf hg h) (Eventually.of_forall hlp)
  exact (MemLp.coeFn_toLp u).symm.trans_le (((Lp.coeFn_le _ _).2 hgk).trans_eq (MemLp.coeFn_toLp v))

private lemma nonnegative_tendsto_of_le {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hle : ∀ᶠ n in atTop, a n ≤ ε n) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε (Eventually.of_forall ha) hle

private lemma l1Norm_finset_tendsto {A I : Type*} [MeasurableSpace A] {μ : Measure A}
    {s : Finset I} {f : ℕ → I → A → ℝ} (hi : ∀ n i, Integrable (f n i) μ)
    (hlim : ∀ i ∈ s, Tendsto (fun n => l1Norm μ (f n i)) atTop (𝓝 0)) :
    Tendsto (fun n => l1Norm μ (fun a => ∑ i ∈ s, f n i a)) atTop (𝓝 0) := by
  classical
  have hb (n : ℕ) : l1Norm μ (fun a => ∑ i ∈ s, f n i a) ≤ ∑ i ∈ s, l1Norm μ (f n i) := by
    unfold l1Norm
    rw [← integral_finsetSum _ (fun i _ => (hi n i).abs)]
    apply integral_mono (integrable_finsetSum s (fun i _ => hi n i)).abs
       (integrable_finsetSum _ fun i _ => (hi n i).abs)
    exact fun a => Finset.abs_sum_le_sum_abs _ _
  apply nonnegative_tendsto_of_le _ (fun n => l1Norm_nonneg _ _) (Eventually.of_forall hb)
  simpa using tendsto_finsetSum s hlim

section Limit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Process Ω μ)

private def Process.convexIncrement (w : ∀ n, Weights n) (n : ℕ) (t : ℝ) : Ω → ℝ :=
  (w n).avg (fun i => P.approxIncrement (horizon i) t)

private lemma Process.convexIncrement_int (w : ∀ n, Weights n) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (P.convexIncrement w n t) μ := memLp_one_iff_integrable.1 <|
      avg_memLp (w n) fun i => memLp_one_iff_integrable.2
        (P.approxIncrement_int (by dsimp [horizon]; positivity) ht)

private lemma Process.convexIncrement_eq (w : ∀ n, Weights n) (n : ℕ) :
    Function.uncurry (P.convexIncrement w n) = fun z : ℝ × Ω =>
      ∑ i ∈ (w n).terms, (w n).weight i * P.approxIncrement (horizon i.val) z.1 z.2 := by
  funext z
  change P.convexIncrement w n z.1 z.2 = _
  simp [Process.convexIncrement, Weights.avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma Process.convexIncrement_window (w : ∀ n, Weights n) (n : ℕ) :
    Integrable (Function.uncurry (P.convexIncrement w n)) (unitWindow μ) := by
  rw [P.convexIncrement_eq w n]
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  have hf : Integrable (Function.uncurry P.f) (unitWindow μ) := P.integrable_f_window (b := 1) le_rfl
  exact hf.sub (by
    simpa only [one_mul] using P.dilated_B_int (m := 1) (L := horizon i.val)
      (by dsimp [horizon]; positivity) zero_le_one)

private lemma Process.convexIncrement_error_uniform (w : ∀ n, Weights n) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 R,
      l1Norm μ (fun ω => P.convexIncrement w n (t+s) ω - P.convexIncrement w n t ω -
        P.convexIncrement w n s (P.shift t ω)) ≤ ε := by
  obtain ⟨L, hL⟩ := P.approxIncrement_error_uniform R ε hR hε
  refine ⟨⌈L⌉₊, fun n hn t ht s hs => ?_⟩
  let f (i : ℕ) (ω : Ω) := P.approxIncrement (horizon i) (t+s) ω - P.approxIncrement (horizon i) t ω -
    P.approxIncrement (horizon i) s (P.shift t ω)
  have he : (fun ω => P.convexIncrement w n (t+s) ω - P.convexIncrement w n t ω -
        P.convexIncrement w n s (P.shift t ω)) = (w n).avg f := by
    funext ω
    simp [Process.convexIncrement, Weights.avg, Finset.sum_apply, Pi.smul_apply, f, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib]
  rw [he]
  apply l1Norm_avg_le (w n) f _ _ (fun i hi => hL (horizon i) ?_ t ht s hs)
  · intro i
    have hpos : 0 ≤ horizon i := by dsimp [horizon]; positivity
    exact ((P.approxIncrement_int hpos (add_nonneg ht.1 hs.1)).sub (P.approxIncrement_int hpos ht.1)).sub
      ((P.preserve t).integrable_comp_of_integrable (P.approxIncrement_int hpos hs.1))
  · exact (Nat.le_ceil L).trans (by dsimp [horizon]; exact_mod_cast (le_trans hn (hi.trans (Nat.le_succ _))))

private lemma Process.convexIncrement_partition (w : ∀ n, Weights n) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => l1Norm μ (fun ω => P.convexIncrement w n ((m : ℝ)*t) ω -
      ∑ i ∈ Finset.range m, P.convexIncrement w n t (P.shift ((i : ℝ)*t) ω))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, hL⟩ := P.approxIncrement_partition_error m t (ε/(2*((m : ℝ)+1))) ht (by positivity)
  refine eventually_atTop.2 ⟨⌈L⌉₊, fun n hn => ?_⟩
  let f (i : ℕ) (ω : Ω) := P.approxIncrement (horizon i) ((m : ℝ)*t) ω -
    ∑ j ∈ Finset.range m, P.approxIncrement (horizon i) t (P.shift ((j : ℝ)*t) ω)
  have he : (fun ω => P.convexIncrement w n ((m : ℝ)*t) ω -
      ∑ i ∈ Finset.range m, P.convexIncrement w n t (P.shift ((i : ℝ)*t) ω)) = (w n).avg f := by
    funext ω
    simp only [f, Process.convexIncrement, Weights.avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [he, Real.dist_eq, sub_zero, abs_of_nonneg (l1Norm_nonneg _ _)]
  have hfi (i : ℕ) : Integrable (f i) μ := by
    have hpos : 0 ≤ horizon i := by dsimp [horizon]; positivity
    exact (P.approxIncrement_int (t := (m : ℝ)*t) hpos (mul_nonneg (Nat.cast_nonneg _) ht)).sub
      (integrable_finsetSum (Finset.range m) fun j _ =>
        (P.preserve ((j : ℝ)*t)).integrable_comp_of_integrable (P.approxIncrement_int hpos ht))
  have hb := l1Norm_avg_le (w n) f hfi ((m : ℝ)*(ε/(2*((m : ℝ)+1))))
    (fun i hi => hL (horizon i) ((Nat.le_ceil L).trans (by
      dsimp [horizon]; exact_mod_cast (le_trans hn (hi.trans (Nat.le_succ _))))) t ⟨ht,le_rfl⟩)
  apply hb.trans_lt
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2*((m : ℝ)+1))]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Recover a section at a fixed short time by averaging the cocycle relation in its other argument. -/
private def Process.smooth (G : ℝ × Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  2 * ∫ u in 0..(1/2 : ℝ), G (t+u,ω) - G (u,P.shift t ω)

private lemma Process.smooth_meas {G : ℝ × Ω → ℝ} (hg : Measurable G) :
    Measurable (Function.uncurry (P.smooth G)) := by
  apply measurable_const.mul
  exact measurable_timeIntegral ((hg.comp ((measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd)).sub
    (hg.comp (measurable_fst.prodMk (P.shift_meas.comp measurable_snd)))) _ _ (by norm_num)

private def Process.sample (G : ℝ × Ω → ℝ) (t : ℝ) (z : ℝ × Ω) : ℝ :=
  G (t+z.1,z.2) - G (z.1,P.shift t z.2)

private lemma shifted_window (t a b : ℝ) :
    MeasurePreserving (fun z : ℝ × Ω => (t+z.1,z.2)) (window μ a b) (window μ (t+a) (t+b)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) t).restrict_preimage
    (s := Ioc (t+a) (t+b)) measurableSet_Ioc
  have he : (fun u : ℝ => t+u) ⁻¹' Ioc (t+a) (t+b) = Ioc a b := by
    ext u
    simp [Set.mem_Ioc]
  rw [he] at h
  exact h.prod (MeasurePreserving.id μ)

private lemma small_window_le {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    window μ a b ≤ unitWindow μ := by
  rw [window, unitWindow, unitTime, restrict_prod_eq_prod_univ, restrict_prod_eq_prod_univ]
  apply restrict_mono
  · exact Set.prod_mono (Ioc_subset_Ioc ha hb) subset_rfl
  · rfl

private lemma Process.sample_int {G : ℝ × Ω → ℝ} (hg : Integrable G (unitWindow μ))
    {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    Integrable (P.sample G t) (window μ 0 (1/2)) := by
  apply Integrable.sub
  · apply (shifted_window t 0 (1/2)).integrable_comp_of_integrable
    exact hg.mono_measure (small_window_le (by linarith [ht.1]) (by linarith [ht.2]))
  · apply ((MeasurePreserving.id (volume.restrict (Ioc 0 (1/2 : ℝ)))).prod (P.preserve t)).integrable_comp_of_integrable
    exact hg.mono_measure (small_window_le le_rfl (by norm_num))

private lemma l1Norm_timeIntegral_le {f : ℝ × Ω → ℝ} {a b : ℝ} (h : a ≤ b)
    (hf : Integrable f (window μ a b)) :
    l1Norm μ (fun ω => ∫ u in a..b, f (u,ω)) ≤ l1Norm (window μ a b) f := by
  simp only [l1Norm, window, integral_of_le h]
  rw [integral_prod_symm _ hf.abs]
  apply integral_mono hf.integral_prod_right.abs hf.abs.integral_prod_right
  intro ω
  exact abs_integral_le_integral_abs

private lemma Process.smooth_int {G : ℝ × Ω → ℝ} (hg : Integrable G (unitWindow μ))
    {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) : Integrable (P.smooth G t) μ := by
  change Integrable (fun ω => 2 * ∫ u in 0..(1/2 : ℝ), P.sample G t (u,ω)) μ
  rw [show (fun ω => 2 * ∫ u in 0..(1/2 : ℝ), P.sample G t (u,ω)) =
    (fun ω => 2 * ∫ u in Ioc (0 : ℝ) (1/2), P.sample G t (u,ω)) by
      funext; rw [integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]]
  exact (P.sample_int hg ht).integral_prod_right.const_mul (2 : ℝ)

private lemma Process.smooth_sub_le {F G : ℝ × Ω → ℝ}
    (hf : Integrable F (unitWindow μ)) (hg : Integrable G (unitWindow μ))
    {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    l1Norm μ (P.smooth F t - P.smooth G t) ≤ 4*l1Norm (unitWindow μ) (F-G) := by
  have h₁ := P.sample_int hf ht
  have h₂ := P.sample_int hg ht
  have he : P.smooth F t - P.smooth G t =ᵐ[μ]
      (2 : ℝ) • (fun ω => ∫ u in 0..(1/2 : ℝ), P.sample (F-G) t (u,ω)) := by
    filter_upwards [h₁.prod_left_ae, h₂.prod_left_ae] with ω hw₁ hw₂
    change (2 * (∫ u in 0..(1/2 : ℝ), P.sample F t (u,ω)) -
      2 * (∫ u in 0..(1/2 : ℝ), P.sample G t (u,ω))) =
      2 * (∫ u in 0..(1/2 : ℝ), P.sample (F-G) t (u,ω))
    simp only [integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [← mul_sub, ← MeasureTheory.integral_sub hw₁ hw₂]
    congr 2
    ext u
    simp only [Process.sample, Pi.sub_apply]
    ring
  rw [l1Norm_congr he, l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have ha := l1Norm_timeIntegral_le (by norm_num : (0 : ℝ) ≤ 1/2) (P.sample_int (hf.sub hg) ht)
  have hp₁ := shifted_window (μ := μ) t 0 (1/2)
  have hp₂ := (MeasurePreserving.id (volume.restrict (Ioc 0 (1/2 : ℝ)))).prod (P.preserve t)
  have hle₁ : window μ (t+0) (t+1/2) ≤ unitWindow μ := small_window_le (by linarith [ht.1]) (by linarith [ht.2])
  have hle₂ : window μ 0 (1/2) ≤ unitWindow μ := small_window_le le_rfl (by norm_num)
  have hnorm : l1Norm (window μ 0 (1/2)) (P.sample (F-G) t) ≤ 2*l1Norm (unitWindow μ) (F-G) := by
    let f := (F-G) ∘ (fun z : ℝ × Ω => (t+z.1,z.2))
    let g := (F-G) ∘ (fun z : ℝ × Ω => (z.1,P.shift t z.2))
    change l1Norm _ (f-g) ≤ _
    have hfi : Integrable f (window μ 0 (1/2)) := hp₁.integrable_comp_of_integrable ((hf.sub hg).mono_measure hle₁)
    have hgi : Integrable g (window μ 0 (1/2)) := hp₂.integrable_comp_of_integrable ((hf.sub hg).mono_measure hle₂)
    apply (l1Norm_add hfi hgi.neg).trans
    rw [show l1Norm (window μ 0 (1/2)) (-g) = l1Norm (window μ 0 (1/2)) g from
      integral_congr_ae (ae_of_all _ fun z => abs_neg (g z))]
    have hh₁ : l1Norm _ f = l1Norm (window μ (t+0) (t+1/2)) (F-G) :=
      l1Norm_mp hp₁ ((hf.sub hg).mono_measure hle₁)
    have hh₂ : l1Norm (window μ 0 (1/2)) g = l1Norm (window μ 0 (1/2)) (F-G) :=
      l1Norm_mp hp₂ ((hf.sub hg).mono_measure hle₂)
    rw [hh₁, hh₂]
    linarith [l1Norm_mono_measure hle₁ (hf.sub hg), l1Norm_mono_measure hle₂ (hf.sub hg)]
  linarith

private lemma Process.convexIncrement_to_smooth (w : ∀ n, Weights n) {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    Tendsto (fun n => l1Norm μ (P.convexIncrement w n t -
      P.smooth (Function.uncurry (P.convexIncrement w n)) t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := P.convexIncrement_error_uniform w 1 (ε/4) zero_le_one (by positivity)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  let F := Function.uncurry (P.convexIncrement w n)
  let E (z : ℝ × Ω) := P.sample F t z - P.convexIncrement w n t z.2
  have he : Integrable E (window μ 0 (1/2)) :=
    (P.sample_int (P.convexIncrement_window w n) ht).sub ((P.convexIncrement_int w n ht.1).comp_snd (volume.restrict (Ioc 0 (1/2 : ℝ))))
  have hE : l1Norm (window μ 0 (1/2)) E ≤ (ε/4)*(1/2) := by
    simp only [l1Norm, window]
    rw [integral_prod _ he.abs]
    apply (integral_mono_ae he.abs.integral_prod_left (integrable_const (ε/4)) ?_).trans_eq
    · simp [mul_comm]
    · change ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (1/2)), (∫ ω, |E (u,ω)| ∂μ) ≤ ε/4
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun u hu => ?_
      have h := hN n hn t ⟨ht.1, by linarith [ht.2]⟩ u ⟨hu.1.le, by linarith [hu.2]⟩
      simpa [E, Process.sample, F, Function.uncurry, l1Norm, sub_right_comm] using h
  have heq : P.smooth F t - P.convexIncrement w n t =ᵐ[μ]
      (2 : ℝ) • fun ω => ∫ u in 0..(1/2 : ℝ), E (u,ω) := by
    filter_upwards [(P.sample_int (P.convexIncrement_window w n) ht).prod_left_ae] with ω hω
    have hω' := intervalIntegrable_of_Ioc (by norm_num : (0 : ℝ) ≤ 1/2) hω
    change P.smooth F t ω - P.convexIncrement w n t ω = _
    simp only [Process.smooth, E, Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_sub hω' intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    change 2 * (∫ u in 0..(1/2 : ℝ), P.sample F t (u,ω)) - _ = _
    ring
  change dist (l1Norm μ (P.convexIncrement w n t - P.smooth F t)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Norm_nonneg _ _), l1Norm_sub_symm,
    l1Norm_congr heq, l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [l1Norm_timeIntegral_le (by norm_num : (0 : ℝ) ≤ 1/2) he]

private def mesh (t : ℝ) : ℕ := 2*(⌈t⌉₊+1)

private lemma mesh_pos (t : ℝ) : 0 < (mesh t : ℝ) := by unfold mesh; positivity

private lemma mesh_point {t : ℝ} (ht : 0 ≤ t) : t / (mesh t : ℝ) ∈ Icc 0 (1/2 : ℝ) := by
  refine ⟨div_nonneg ht (mesh_pos _).le, (div_le_iff₀ (mesh_pos _)).2 ?_⟩
  unfold mesh
  push_cast
  linarith [Nat.le_ceil t]

private def Process.limit (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (mesh t), W (t/(mesh t : ℝ))
    (P.shift ((i : ℝ)*(t/(mesh t : ℝ))) ω)

private lemma Process.limit_meas {W : ℝ → Ω → ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (P.limit W)) := by
  let f (q : ℕ × (ℝ × Ω)) : ℝ := ∑ i ∈ Finset.range q.1, W (q.2.1/(q.1 : ℝ))
    (P.shift ((i : ℝ)*(q.2.1/(q.1 : ℝ))) q.2.2)
  have hf : Measurable f := measurable_from_prod_countable_right fun m => by
    change Measurable (fun p : ℝ × Ω => ∑ i ∈ Finset.range m, W (p.1/(m : ℝ))
      (P.shift ((i : ℝ)*(p.1/(m : ℝ))) p.2))
    exact Finset.measurable_sum (Finset.range m) fun i _ =>
      hW.comp ((measurable_fst.div_const (m : ℝ)).prodMk (P.shift_meas.comp
        (((measurable_const (a := (i : ℝ))).mul (measurable_fst.div_const (m : ℝ))).prodMk measurable_snd)))
  have hm : Measurable mesh := measurable_const.mul (Nat.measurable_ceil.add measurable_const)
  exact hf.comp ((hm.comp measurable_fst).prodMk measurable_id)

private lemma Process.exists_limit :
    ∃ Y : ℝ → Ω → ℝ, Measurable (Function.uncurry Y) ∧
      (∀ t ≥ 0, Integrable (Y t) μ) ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → Y (s+t) =ᵐ[μ] fun ω => Y s ω + Y t (P.shift s ω)) ∧
      (∀ t ≥ 0, Y t ≤ᵐ[μ] P.f t) ∧ (∀ t ≥ 0, (∫ ω, Y t ω ∂μ) = P.c*t) := by
  let ν := unitWindow μ
  let b (n : ℕ) (z : ℝ × Ω) := P.averagedDefect (horizon n) z.1 z.2
  have hi (n : ℕ) : Integrable (b n) ν := by
    simpa only [one_mul] using P.dilated_B_int (m := 1) (L := horizon n) (by dsimp [horizon]; positivity) zero_le_one
  obtain ⟨w, B, hBm, hBi, hconv⟩ := compact_averages b
    (fun i => P.averagedDefect_meas (by dsimp [horizon]; positivity)) hi
    (fun i z => P.averagedDefect_nonneg (by dsimp [horizon]; positivity) _ _) P.averagedDefect_tail_bound
  let G (z : ℝ × Ω) := P.f z.1 z.2 - B z
  have hG : Integrable G ν := (P.integrable_f_window (b := 1) le_rfl).sub hBi
  have hGm : Measurable G := P.f_meas.sub hBm
  let F (n : ℕ) := Function.uncurry (P.convexIncrement w n)
  have hF (n : ℕ) : Integrable (F n) ν := P.convexIncrement_window w n
  have hFG : Tendsto (fun n => l1Norm ν (F n-G)) atTop (𝓝 0) := by
    convert hconv using 1
    funext n
    rw [l1Norm_sub_symm ν ((w n).avg b) B]
    congr 1
    funext z
    change (w n).avg (fun i => P.approxIncrement (horizon i) z.1) z.2 - (P.f z.1 z.2 - B z) = _
    simp only [Weights.avg, Process.approxIncrement, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, (w n).total, one_mul, b]
    ring
  let W := P.smooth G
  let Y := P.limit W
  have hYmeas := P.limit_meas (P.smooth_meas hGm)
  have hYi (t : ℝ) (ht : 0 ≤ t) : Integrable (Y t) μ :=
    integrable_finsetSum _ fun i _ => (P.preserve _).integrable_comp_of_integrable (P.smooth_int hG (mesh_point ht))
  have hsmall (t : ℝ) (ht : t ∈ Icc 0 (1/2 : ℝ)) :
      Tendsto (fun n => l1Norm μ (P.convexIncrement w n t - W t)) atTop (𝓝 0) := by
    have he (n : ℕ) := l1Norm_sub_triangle (P.convexIncrement_int w n ht.1) (P.smooth_int (hF n) ht) (P.smooth_int hG ht)
    have hb (n : ℕ) := P.smooth_sub_le (hF n) hG ht
    have hl := (P.convexIncrement_to_smooth w ht).add (hFG.const_mul 4)
    exact nonnegative_tendsto_of_le (by simpa using hl) (fun _ => l1Norm_nonneg _ _)
      (Eventually.of_forall fun n => (he n).trans (add_le_add_right (hb n) _))
  have hY (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => l1Norm μ (P.convexIncrement w n t - Y t)) atTop (𝓝 0) := by
    let m := mesh t
    let s := t/(m : ℝ)
    have hs := mesh_point ht
    have he : (m : ℝ)*s = t := by
      dsimp [s]
      rw [mul_comm, div_mul_cancel₀ _ (show (m : ℝ) ≠ 0 from (mesh_pos t).ne')]
    let V (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range m, P.convexIncrement w n s (P.shift ((i : ℝ)*s) ω)
    have hiV (n : ℕ) : Integrable (V n) μ := integrable_finsetSum _ fun i _ =>
      (P.preserve _).integrable_comp_of_integrable (P.convexIncrement_int w n hs.1)
    have h₁ := P.convexIncrement_partition w m hs.1
    rw [he] at h₁
    change Tendsto (fun n => l1Norm μ (P.convexIncrement w n t - V n)) atTop (𝓝 0) at h₁
    have h₂ : Tendsto (fun n => l1Norm μ (V n - Y t)) atTop (𝓝 0) := by
      let f (n i : ℕ) := (P.convexIncrement w n s-W s) ∘ P.shift ((i : ℝ)*s)
      have hfi (n i : ℕ) : Integrable (f n i) μ := (P.preserve _).integrable_comp_of_integrable
        ((P.convexIncrement_int w n hs.1).sub (P.smooth_int hG hs))
      have hl (i : ℕ) : Tendsto (fun n => l1Norm μ (f n i)) atTop (𝓝 0) := by
        convert hsmall s hs using 1
        funext n
        exact l1Norm_mp (P.preserve ((i : ℝ)*s)) ((P.convexIncrement_int w n hs.1).sub (P.smooth_int hG hs))
      convert l1Norm_finset_tendsto (s := Finset.range m) hfi (fun i _ => hl i) using 1
      funext n
      congr 1
      funext ω
      simp [V,Y,Process.limit,m,s,f,Finset.sum_sub_distrib]
    exact nonnegative_tendsto_of_le (by simpa using h₁.add h₂) (fun _ => l1Norm_nonneg _ _)
      (Eventually.of_forall fun n => l1Norm_sub_triangle (P.convexIncrement_int w n ht) (hiV n) (hYi t ht))
  refine ⟨Y, hYmeas, hYi, ?_, ?_, ?_⟩
  · intro s t hs ht
    let E (n : ℕ) (ω : Ω) := P.convexIncrement w n (s+t) ω - P.convexIncrement w n s ω - P.convexIncrement w n t (P.shift s ω)
    let e (ω : Ω) := Y (s+t) ω - Y s ω - Y t (P.shift s ω)
    have he : Integrable e μ := ((hYi _ (add_nonneg hs ht)).sub (hYi _ hs)).sub
      ((P.preserve s).integrable_comp_of_integrable (hYi t ht))
    have hE : Tendsto (fun n => l1Norm μ (E n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N,hN⟩ := P.convexIncrement_error_uniform w (s+t) (ε/2) (add_nonneg hs ht) (by positivity)
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Norm_nonneg _ _)]
      exact (hN n hn s ⟨hs, by linarith⟩ t ⟨ht, by linarith⟩).trans_lt (by linarith)
    let f (n : ℕ) : Ω → ℝ := Y (s+t) - P.convexIncrement w n (s+t)
    let g (n : ℕ) : Ω → ℝ := P.convexIncrement w n s - Y s
    let k (n : ℕ) : Ω → ℝ := (P.convexIncrement w n t - Y t) ∘ P.shift s
    have hf n : Integrable (f n) μ := (hYi _ (by positivity)).sub (P.convexIncrement_int w n (by positivity))
    have hg n : Integrable (g n) μ := (P.convexIncrement_int w n hs).sub (hYi s hs)
    have hk n : Integrable (k n) μ := (P.preserve s).integrable_comp_of_integrable
      ((P.convexIncrement_int w n ht).sub (hYi t ht))
    have hEn n : Integrable (E n) μ := ((P.convexIncrement_int w n (add_nonneg hs ht)).sub
      (P.convexIncrement_int w n hs)).sub ((P.preserve s).integrable_comp_of_integrable (P.convexIncrement_int w n ht))
    have hfb : Tendsto (fun n => l1Norm μ (f n)) atTop (𝓝 0) := by
      simpa only [f, l1Norm_sub_symm μ (Y (s+t))] using hY (s+t) (add_nonneg hs ht)
    have hkb : Tendsto (fun n => l1Norm μ (k n)) atTop (𝓝 0) := by
      simpa only [k, l1Norm_mp (P.preserve s) ((P.convexIncrement_int w _ ht).sub (hYi t ht))] using hY t ht
    have hb (n : ℕ) : l1Norm μ e ≤ l1Norm μ (E n) + l1Norm μ (f n) + l1Norm μ (g n) + l1Norm μ (k n) := by
      have hsum : e = E n + f n + g n + k n := by funext ω; simp only [E,e,f,g,k,Pi.add_apply, Pi.sub_apply, Function.comp_apply]; ring
      rw [hsum]
      linarith [l1Norm_add (hEn n) (hf n), l1Norm_add ((hEn n).add (hf n)) (hg n),
        l1Norm_add (((hEn n).add (hf n)).add (hg n)) (hk n)]
    have hl := ((hE.add hfb).add (hY s hs)).add hkb
    have h0 : l1Norm μ e ≤ 0 := ge_of_tendsto (by simpa using hl) (Eventually.of_forall hb)
    exact (l1Norm_eq_zero_ae he (le_antisymm h0 (l1Norm_nonneg _ _))).mono fun ω hω => by
      change Y (s+t) ω - Y s ω - Y t (P.shift s ω) = 0 at hω
      linarith
  · intro t ht
    apply ae_le_of_lass_tendsto (fun n => P.convexIncrement_int w n ht) (hYi t ht) (P.f_int t) (hY t ht)
    intro n
    refine ae_of_all _ fun ω => ?_
    change (w n).avg (fun i => P.approxIncrement (horizon i) t) ω ≤ P.f t ω
    simp only [Weights.avg, Process.approxIncrement, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, (w n).total, one_mul]
    exact sub_le_self _ (Finset.sum_nonneg fun i hi =>
      mul_nonneg ((w n).nonneg i hi) (P.averagedDefect_nonneg (by dsimp [horizon]; positivity) _ _))
  · intro t ht
    have hm : Tendsto (fun n => (∫ ω, P.convexIncrement w n t ω ∂μ)) atTop (𝓝 (P.c*t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨L,hL⟩ := P.mean_B_uniform t (ε/2) ht (by positivity)
      refine eventually_atTop.2 ⟨⌈L⌉₊, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hi (i : Tail n) : Integrable (P.approxIncrement (horizon i.val) t) μ := P.approxIncrement_int (by dsimp [horizon]; positivity) ht
      simp only [Process.convexIncrement, Weights.avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
      simp only [MeasureTheory.integral_const_mul]
      rw [← one_mul (P.c*t), ← (w n).total, Finset.sum_mul, ← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
      calc
        _ ≤ ∑ i ∈ (w n).terms, (w n).weight i * (ε/2) := by
          apply Finset.sum_le_sum
          intro i hi'
          rw [abs_mul, abs_of_nonneg ((w n).nonneg i hi')]
          apply mul_le_mul_of_nonneg_left _ ((w n).nonneg i hi')
          have he := hL (horizon i.val) ((Nat.le_ceil L).trans (by
            dsimp [horizon]; exact_mod_cast (hn.trans (i.property.trans (Nat.le_succ _))))) t ⟨ht,le_rfl⟩
          change |(∫ a, P.f t a - P.averagedDefect (horizon i.val) t a ∂μ) - P.c*t| ≤ _
          rw [MeasureTheory.integral_sub (P.f_int _) (P.averagedDefect_int (by dsimp [horizon]; positivity) ht)]
          rw [← abs_neg]
          unfold Process.mean at he
          convert he using 1 <;> ring
        _ < ε := by rw [← Finset.sum_mul, (w n).total, one_mul]; linarith
    have hm' : Tendsto (fun n => (∫ ω, P.convexIncrement w n t ω ∂μ)) atTop (𝓝 (∫ ω, Y t ω ∂μ)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      apply nonnegative_tendsto_of_le (hY t ht) (fun _ => dist_nonneg)
      refine Eventually.of_forall fun n => ?_
      rw [Real.dist_eq, ← MeasureTheory.integral_sub (P.convexIncrement_int w n ht) (hYi t ht)]
      exact abs_integral_le_integral_abs
    exact tendsto_nhds_unique hm' hm

end Limit
end KingmanContinuous

open KingmanContinuous
open scoped NNReal

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_39638.main := by
  classical
  intro Ω inst μ instProb shift X c hshift hshift0 hshiftAdd hpres hX hsub hshort hrate
  letI : MeasurableSpace Ω := inst
  letI : IsProbabilityMeasure μ := instProb
  obtain ⟨hxmeas, hxint, hxcov⟩ := hX
  obtain ⟨h, hh, hhbound⟩ := hshort
  let θ (r : ℝ) := shift r.toNNReal
  let F (t : ℝ) (ω : Ω) := if 0 < t then X 0 t.toNNReal ω else 0
  have hθ : Measurable (Function.uncurry θ) := hshift.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hsum (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (s+t).toNNReal = s.toNNReal + t.toNNReal := Real.toNNReal_add hs ht
  have hF (t : ℝ) (ht : 0 < t) : F t = X 0 t.toNNReal := by
    funext ω
    exact if_pos ht
  have hF0 : F 0 = 0 := by funext ω; simp [F]
  have hP : ∀ t : ℝ, Integrable (F t) μ := by
    intro t
    by_cases ht : 0 < t
    · rw [hF t ht]; exact hxint 0 _ (Real.toNNReal_pos.2 ht)
    · have he : F t = 0 := by funext ω; simp [F, ht]
      rw [he]; exact integrable_zero _ _ _
  let P : Process Ω μ :=
    { shift := θ
      f := F
      shift_meas := hθ
      f_meas := by
        have hm : Measurable (fun z : ℝ × Ω => X 0 z.1.toNNReal z.2) := hxmeas.comp
          ((measurable_const.prodMk (measurable_real_toNNReal.comp measurable_fst)).prodMk measurable_snd)
        exact hm.piecewise (measurableSet_lt measurable_const measurable_fst) measurable_const
      shift_zero := by simpa [θ] using hshift0
      shift_add := fun s t hs ht ω => by
        change shift (s+t).toNNReal ω = shift t.toNNReal (shift s.toNNReal ω)
        rw [hsum s t hs ht, hshiftAdd]
      preserve := fun t => hpres t.toNNReal
      f_zero := fun ω => congrFun hF0 ω
      f_int := hP
      subadd := by
        intro s t hs ht
        rcases hs.eq_or_lt with hs0 | hs0
        · subst s
          exact ae_of_all _ fun ω => by simp [θ, hshift0, hF0]
        rcases ht.eq_or_lt with ht0 | ht0
        · subst t
          exact ae_of_all _ fun ω => by simp [hF0]
        have hs' := Real.toNNReal_pos.2 hs0
        have ht' := Real.toNNReal_pos.2 ht0
        have hcov := hxcov s.toNNReal 0 t.toNNReal ht'
        rw [add_zero] at hcov
        filter_upwards [hsub, hcov] with ω hsubω hcovω
        have h := hsubω 0 s.toNNReal (s.toNNReal+t.toNNReal) hs'
          (lt_add_of_pos_right _ ht')
        rw [hcovω] at h
        simpa [hF s hs0, hF t ht0, hF (s+t) (add_pos hs0 ht0), hsum s t hs ht, θ] using h
      envelope := fun ω => |h ω|
      envelope_int := hh.abs
      upper := by
        intro t ht ht₁
        filter_upwards [hhbound] with ω hω
        rcases ht.eq_or_lt with ht0 | ht0
        · subst t; simpa [hF0] using abs_nonneg (h ω)
        · have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht0
          have ht'' : t.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe).2 (by simpa using ht₁)
          rw [hF t ht0]
          exact (le_abs_self _).trans ((hω 0 t.toNNReal ht' ht'').trans (le_abs_self _))
      c := c
      rate := by
        have hm := hrate.comp tendsto_real_toNNReal_atTop
        apply hm.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp [Function.comp_def, hF t ht, Real.coe_toNNReal t ht.le] }
  obtain ⟨Y₀, hm, hi, ha, hl, hc⟩ := P.exists_limit
  let Y (s t : ℝ≥0) (ω : Ω) := Y₀ ((t : ℝ) - s) (shift s ω)
  have hYint {s t : ℝ≥0} (hst : s < t) : Integrable (Y s t) μ :=
    (hpres s).integrable_comp_of_integrable (hi _ (by exact sub_nonneg.2 (by exact_mod_cast hst.le)))
  have diff (s t : ℝ≥0) (hst : s ≤ t) : ((t : ℝ) - s).toNNReal = t-s := by
    apply NNReal.eq
    rw [NNReal.coe_sub hst, Real.coe_toNNReal _ (sub_nonneg.2 (by exact_mod_cast hst))]
  refine ⟨Y, ⟨?_, @hYint, ?_⟩, ?_, ?_, ?_⟩
  · exact hm.comp
      (((measurable_coe_nnreal_real.comp measurable_fst.snd).sub
        (measurable_coe_nnreal_real.comp measurable_fst.fst)).prodMk
        (hshift.comp (measurable_fst.fst.prodMk measurable_snd)))
  · intro r s t hst
    refine ae_of_all _ fun ω => ?_
    simp only [Y, NNReal.coe_add, hshiftAdd]
    rw [show (r : ℝ) + t - ((r : ℝ) + s) = (t : ℝ) - s by ring]
  · have hz : ∀ t : ℝ≥0, 0 < t → (∫ ω, Y 0 t ω ∂μ) / (t : ℝ) = c := by
      intro t ht
      have h := hc (t : ℝ) t.coe_nonneg
      simp only [Y, hshift0, NNReal.coe_zero, sub_zero]
      rw [show (∫ ω, Y₀ ↑t ω ∂μ) = c*(t : ℝ) from h, mul_div_cancel_right₀]
      exact_mod_cast ht.ne'
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    exact (hz t ht).symm
  · intro r s t hrs hst
    have hs : 0 ≤ (s : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrs.le)
    have ht : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst.le)
    have h₀ := (hpres r).quasiMeasurePreserving.ae_eq_comp (ha _ _ hs ht)
    filter_upwards [h₀] with ω hω
    simp only [Function.comp_apply] at hω
    have he : ((s : ℝ)-r) + ((t : ℝ)-s) = (t : ℝ)-r := by ring
    rw [he] at hω
    have hθdiff : P.shift ((s : ℝ)-r) = shift (s-r) := by
      change shift (((s : ℝ)-r).toNNReal) = _
      rw [diff _ _ hrs.le]
    rw [hθdiff, ← hshiftAdd, add_tsub_cancel_of_le hrs.le] at hω
    exact hω
  · intro s t hst
    have hpos : 0 < (t : ℝ)-s := sub_pos.2 (by exact_mod_cast hst)
    have hh₀ := (hpres s).quasiMeasurePreserving.tendsto_ae.eventually (hl _ hpos.le)
    have hcov := hxcov s 0 (t-s) (tsub_pos_of_lt hst)
    rw [add_zero, add_tsub_cancel_of_le hst.le] at hcov
    filter_upwards [hh₀, hcov] with ω he hcω
    change Y₀ ((t : ℝ)-s) (shift s ω) ≤ P.f ((t : ℝ)-s) (shift s ω) at he
    change Y₀ ((t : ℝ)-s) (shift s ω) ≤ X s t ω
    rw [hcω]
    simpa [show P.f ((t : ℝ)-s) = F ((t : ℝ)-s) by rfl, hF _ hpos, diff _ _ hst.le] using he
